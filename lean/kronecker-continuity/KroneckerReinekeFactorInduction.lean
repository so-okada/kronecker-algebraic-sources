import KroneckerReinekeFactorExact
/-! One common tuple of constrained rows is injective on all factors
of a fixed semistable representation outside the prescribed stable orbit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Reineke.Factors
open Module MeasureTheory KroneckerFiniteQuiverHom KroneckerReflectionPairModel
open Reineke.Incidence
variable {m a b x y t n : ℕ}

def Good (M : PairRep m x y) (N : PairRep m a b) (w : Fin (n*a) → rows N t) : Prop :=
  ∀ v : Vectors a t x, (∀ i, action M v (w i).val = 0) → v = 0

theorem naturality {u v : ℕ} {M : PairRep m x y} {S : PairRep m u v}
    (p : Space x →ₗ[ℂ] Space u) (q : Space y →ₗ[ℂ] Space v)
    (h : ∀ k z, q (M k z) = S k (p z)) (z : Vectors a t x) (w : Row m a t) :
    q (action M z w) = action S (p ∘ z) w := by
  change q (∑ i, ∑ k, w i k • M k (z i)) = ∑ i, ∑ k, w i k • S k (p (z i))
  simp only [map_sum,map_smul,h]

theorem extension {M : PairRep m x y} {N : PairRep m a b} {w : Fin (n*a) → rows N t}
    {U : Submodule ℂ (Space x)} {W : Submodule ℂ (Space y)} (h : PairInvariant M U W)
    (hs : Good (sub h) N w) (ht : Good (quot h) N w) : Good M N w := by
  intro z hz
  have hp : out U ∘ z = 0 := by
    apply ht
    intro i
    rw [← naturality _ _ (quot_square h), hz, map_zero]
  choose u hu using fun i => exact_at U (z i) (congrFun hp i)
  have he : incl U ∘ u = z := funext hu
  have hu0 : u = 0 := by
    apply hs
    intro i
    apply incl_inj W
    rw [map_zero,naturality _ _ (sub_square h),he,hz]
  rw [← he,hu0]
  funext i
  exact map_zero _

variable {N : PairRep m a b} [MeasurableSpace (Fin (n*a) → rows N t)]
    [BorelSpace (Fin (n*a) → rows N t)] (μ : Measure (Fin (n*a) → rows N t))
    [μ.IsAddHaarMeasure]

theorem generic_good {x y : ℕ} (ha : 0 < a) (hs : PairStable N)
    (hn : 2*a*a < n) (ht : a+t = n*b) (M : PairRep m x y) (hm : Weak a b M)
    (he : b*x = a*y) (hx : x ≤ a) (ho : x < a ∨ ¬ Strict a b M) :
    ∀ᵐ w ∂μ, Good M N w := by
  by_cases h : Strict a b M
  · have hu := unlinked_small N M hs hm (ho.resolve_right (not_not.mpr h))
    exact avoiding_rows μ (system M N t) hx he hn ht (strict_bound M N h hu)
  unfold Strict at h
  push Not at h
  obtain ⟨U,W,hi,hp,hl,hge⟩ := h
  have hu : b * dim U = a * dim W := le_antisymm (hm U W hi) hge
  have dx : codim U + dim U = x := by
    simpa [Space,codim,dim] using U.finrank_quotient_add_finrank
  have dy : codim W + dim W = y := by
    simpa [Space,codim,dim] using W.finrank_quotient_add_finrank
  have hv : b * codim U = a * codim W := by
    suffices H : b * codim U + b * dim U = a * codim W + b * dim U from Nat.add_right_cancel H
    conv => rhs; rw [hu]
    rw [← Nat.mul_add,← Nat.mul_add,dx,dy,he]
  change 0 < dim U + dim W at hp
  change dim U + dim W < x + y at hl
  have hpos : 0 < dim U := by
    by_contra! hz
    rw [show dim U = 0 by omega,mul_zero] at hu
    have := (Nat.mul_eq_zero.mp hu.symm).resolve_left ha.ne'
    omega
  have hcod : 0 < codim U := by
    by_contra! hz
    rw [show codim U = 0 by omega,mul_zero] at hv
    have := (Nat.mul_eq_zero.mp hv.symm).resolve_left ha.ne'
    omega
  have hsub := weak_sub hm (sub hi) (incl U) (incl W) (incl_inj U) (incl_inj W) (sub_square hi)
  have hquot := weak_quot hm (quot hi) (out U) (out W) (out_surj U) (out_surj W)
    (quot_square hi) (by rw [out_ker,out_ker]; exact hu)
  have H₁ := generic_good ha hs hn ht (sub hi) hsub hu (by omega) (.inl (by omega))
  have H₂ := generic_good ha hs hn ht (quot hi) hquot hv (by omega) (.inl (by omega))
  filter_upwards [H₁,H₂] with w hw hw' using extension hi hw hw'
termination_by x
decreasing_by all_goals omega

end Reineke.Factors
