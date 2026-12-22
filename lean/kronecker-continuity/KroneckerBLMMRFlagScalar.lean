import KroneckerBLMMRFlagStability

/-!
# Scalar endomorphisms of stable filtered representations

A filtered endomorphism preserves the line at the first jump of a
nonempty arm. Subtract its eigenvalue on this line. The rank estimate
and stability force the resulting kernel to be the whole representation.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module
open scoped BigOperators

variable {m : ℕ} {R : Finset Label} {θ : Parameter} {A : Blocks m R R}

private theorem zero_of_kernel_vector (hA : θ.Stable A)
    (g : ∀ t, Fibre R t →ₗ[ℂ] Fibre R t)
    (hstep : ∀ t i (x : Fibre R t), x ∈ stepSpace R t i → g t x ∈ stepSpace R t i)
    (hcomm : ∀ e x, g false (arrowMap A e x) = arrowMap A e (g true x))
    (t₀ : Bool) (v : Fibre R t₀) (hn : v ≠ 0) (hv : g t₀ v = 0) :
    ∀ t, g t = 0 := by
  let K : Spaces R := fun t => LinearMap.ker (g t)
  let I : Spaces R := fun t => LinearMap.range (g t)
  have hK : Invariant A K := by
    intro e x hx
    change g true x = 0 at hx
    change g false (arrowMap A e x) = 0
    rw [hcomm, hx, map_zero]
  have hI : Invariant A I := by
    intro e y hy
    obtain ⟨x, hx⟩ := hy
    refine ⟨arrowMap A e x, ?_⟩
    rw [hcomm, hx]
  have hw : θ.wt (⊤ : Spaces R) ≤ θ.wt K + θ.wt I := by
    have center (t : Bool) :
        θ.terminal t * (finrank ℂ ((⊤ : Spaces R) t) : ℤ) =
          θ.terminal t * (finrank ℂ (K t) : ℤ) +
          θ.terminal t * (finrank ℂ (I t) : ℤ) := by
      change θ.terminal t * (finrank ℂ (⊤ : Submodule ℂ (Fibre R t)) : ℤ) = _
      rw [← mul_add, ← Nat.cast_add, finrank_top]
      unfold K I
      rw [add_comm (finrank ℂ (LinearMap.ker (g t))), (g t).finrank_range_add_finrank_ker]
    unfold Parameter.wt
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl (fun t _ => center t))) ?_
    apply Finset.sum_le_sum
    intro i hi
    have he := filtered_rank (g i.1) (stepSpace R i.1 i.2) (stepSpace R i.1 i.2)
      (hstep i.1 i.2)
    have ht : (⊤ : Spaces R) i.1 ⊓ stepSpace R i.1 i.2 = stepSpace R i.1 i.2 :=
      inf_eq_right.mpr le_top
    rw [ht, ← mul_add, ← Nat.cast_add]
    unfold K I
    apply mul_le_mul_of_nonneg_left _ (θ.nonneg i hi)
    exact_mod_cast he
  obtain ⟨hk, hk'⟩ := hA.bound hK
  have hi := (hA.bound hI).1
  rw [hA.1] at hw
  have htop : K = ⊤ := by
    rcases hk' (by omega) with he | he
    · have hvK : v ∈ K t₀ := hv
      rw [he] at hvK
      change v ∈ (⊥ : Submodule ℂ (Fibre R t₀)) at hvK
      rw [Submodule.mem_bot] at hvK
      exact (hn hvK).elim
    · exact he
  intro t
  exact LinearMap.ker_eq_top.mp (congrFun htop t)

/-- A pair of linear endomorphisms preserving the flags and commuting
with every arrow acts by one scalar on both arms. -/
theorem stable_scalar (hA : θ.Stable A)
    (f : ∀ t, Fibre R t →ₗ[ℂ] Fibre R t)
    (hstep : ∀ t i (x : Fibre R t), x ∈ stepSpace R t i → f t x ∈ stepSpace R t i)
    (hcomm : ∀ e x, f false (arrowMap A e x) = arrowMap A e (f true x)) :
    ∃ c : ℂ, ∀ t x, f t x = c • x := by
  by_cases hR : R.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image R (fun j => j.2) hR
    let p : ↥(part i.1 R) := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    let v : Fibre R i.1 := fun j => if j = p then 1 else 0
    have hp : v p = 1 := by simp [v]
    have hn : v ≠ 0 := by
      intro he
      rw [he, Pi.zero_apply] at hp
      exact zero_ne_one hp
    have hv : v ∈ stepSpace R i.1 i.2 := by
      rw [mem_stepSpace]
      intro j hj
      have hne : j ≠ p := by
        intro he
        rw [he] at hj
        exact lt_irrefl i.2 hj
      exact ite_eq_right hne
    let c := f i.1 v p
    have heig : f i.1 v = c • v := by
      funext j
      rw [Pi.smul_apply]
      by_cases he : j = p
      · rw [he, hp, smul_eq_mul, mul_one]
      · obtain ⟨hj, ht⟩ := Finset.mem_filter.mp j.property
        have hlt : i.2 < j.val.2 := lt_of_le_of_ne (hmin j.val hj)
          (fun e => he (Subtype.ext (Prod.ext ht e.symm)))
        have hz := (mem_stepSpace i.1 i.2 _).mp (hstep i.1 i.2 v hv) j hlt
        have hjv : v j = 0 := ite_eq_right he
        rw [hz, hjv, smul_zero]
    let g (t : Bool) : Fibre R t →ₗ[ℂ] Fibre R t := f t - c • LinearMap.id
    have hg (t : Bool) (x : Fibre R t) : g t x = f t x - c • x := rfl
    have hzero : ∀ t, g t = 0 := by
      refine zero_of_kernel_vector hA g ?_ ?_ i.1 v hn ?_
      · intro t n x hx
        rw [hg]
        exact (stepSpace R t n).sub_mem (hstep t n x hx) ((stepSpace R t n).smul_mem c hx)
      · intro e x
        rw [hg, hg, hcomm, map_sub, map_smul]
      · rw [hg, heig, sub_self]
    refine ⟨c, ?_⟩
    intro t x
    apply sub_eq_zero.mp
    rw [← hg, hzero t, LinearMap.zero_apply]
  · refine ⟨0, ?_⟩
    intro t x
    funext j
    exact (hR ⟨j.val, (Finset.mem_filter.mp j.property).1⟩).elim

end BLMMRPrimitive.Flags
end
