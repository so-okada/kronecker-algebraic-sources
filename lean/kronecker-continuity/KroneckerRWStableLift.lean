import KroneckerRWGradingDimensions
import KroneckerRWGradedModuli
import KroneckerStablePositiveSupportConnected

/-! Restriction of a stable representation to the homogeneous subspaces
of a grading gives a stable representation on the weighted cover. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization.Grading
open Module KroneckerFiniteQuiverHom KroneckerAbelianCover
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportStability
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : TypedQuiver} [Fintype Q.V] {d : Q.V → ℕ}
    {R : Representation Q.source Q.target d} {w : Q.A → ℤ}
    (G : Grading R w)

def incl (v : Q.V) (n : ℤ) : Space (G.vector (v,n)) →ₗ[ℂ] Space (d v) :=
  (G.part v n).subtype.comp (Module.finBasis ℂ (G.part v n)).equivFun.symm.toLinearMap

theorem incl_inj (v : Q.V) (n : ℤ) : Function.Injective (G.incl v n) :=
  Subtype.val_injective.comp (Module.finBasis ℂ (G.part v n)).equivFun.symm.injective

def lift : Representation (cover Q w).source (cover Q w).target G.vector where
  arrow e :=
    let i := e.2
    let j := i+w e.1
    let A := (R.arrow e.1).comp (G.incl (Q.source e.1) i)
    (Module.finBasis ℂ (G.part (Q.target e.1) j)).equivFun.toLinearMap.comp
      (A.codRestrict (G.part (Q.target e.1) j) (fun x =>
        G.homogeneous e.1 i _ ((Module.finBasis ℂ (G.part (Q.source e.1) i)).equivFun.symm x).property))

theorem incl_arrow (e : Q.A) (n : ℤ) (x : Space (G.vector (Q.source e,n))) :
    G.incl (Q.target e) (n+w e) (G.lift.arrow (e,n) x) = R.arrow e (G.incl (Q.source e) n x) := by
  simp [incl, lift, LinearMap.comp_apply, LinearMap.codRestrict_apply]

def summand (U : Subrep G.lift) (v : Q.V) (n : ℤ) : Submodule ℂ (Space (d v)) :=
  (U.space (v,n)).map (G.incl v n)

theorem summand_le (U : Subrep G.lift) (v : Q.V) (n : ℤ) :
    G.summand U v n ≤ G.part v n := by
  rintro _ ⟨x,_,rfl⟩
  exact ((Module.finBasis ℂ (G.part v n)).equivFun.symm x).property

def assemble (U : Subrep G.lift) : Subrep R where
  space v := ⨆ n : ℤ, G.summand U v n
  invariant := by
    intro e x hx
    have h : (⨆ n, G.summand U (Q.source e) n) ≤
        (⨆ n, G.summand U (Q.target e) n).comap (R.arrow e) := by
      refine iSup_le ?_
      rintro n _ ⟨y,hy,rfl⟩
      exact Submodule.mem_iSup_of_mem (n+w e)
        (show R.arrow e (G.incl (Q.source e) n y) ∈ G.summand U (Q.target e) (n+w e) from
          ⟨G.lift.arrow (e,n) y,U.invariant (e,n) y hy,G.incl_arrow e n y⟩)
    exact h hx

theorem assembled_rank (U : Subrep G.lift) (v : Q.V) :
    finrank ℂ ((G.assemble U).space v) = ∑ n ∈ G.degrees, finrank ℂ (U.space (v,n)) := by
  let W := fun j : ↥G.degrees => G.summand U v j.val
  have hi : iSupIndep W :=
    ((G.independent v).comp (f := @Subtype.val ℤ (· ∈ G.degrees)) Subtype.val_injective).mono
      (fun j => G.summand_le U v j.val)
  have he : (G.assemble U).space v = ⨆ j, W j := by
    apply le_antisymm
    · refine iSup_le fun n => ?_
      by_cases hn : G.part v n = ⊥
      · exact (G.summand_le U v n).trans (hn.trans_le bot_le)
      · exact le_iSup W ⟨n,G.occupied v n hn⟩
    · exact iSup_le fun j => le_iSup (G.summand U v) j.val
  have hj : Function.Injective (DirectSum.coeLinearMap W) := hi.dfinsupp_lsum_injective
  rw [he, ← DirectSum.range_coeLinearMap, LinearMap.finrank_range_of_inj hj,
      Module.finrank_directSum, Finset.univ_eq_attach, ← Finset.sum_attach G.degrees]
  apply Finset.sum_congr rfl
  intro j _
  exact (Submodule.equivMapOfInjective (G.incl v j.val) (G.incl_inj v j.val)
    (U.space (v,j.val))).finrank_eq.symm

theorem sum_support {M : Type} [AddCommMonoid M] (f : Q.V × ℤ → M)
    (hf : ∀ p, G.vector p = 0 → f p = 0) :
    (∑ p : SupportVertex G.vector, f p.val) = ∑ v, ∑ n ∈ G.degrees, f (v,n) := by
  rw [Finset.univ_eq_attach, Finset.sum_attach, ← Finset.sum_product']
  exact Finset.sum_subset (show G.vector.support ⊆ Finset.univ ×ˢ G.degrees from
    Finsupp.support_onFinset_subset) (fun p _ hp => hf p (Finsupp.notMem_support_iff.mp hp))

theorem rank_zero (U : Subrep G.lift) (p : Q.V × ℤ) (h : G.vector p = 0) :
    finrank ℂ (U.space p) = 0 := by
  have hb := (U.space p).finrank_le
  change _ ≤ finrank ℂ (Space (G.vector p)) at hb
  simpa [Space,h] using hb

theorem size_eq (U : Subrep G.lift) : supportSize G.vector U = size (G.assemble U) := by
  rw [supportSize, size, G.sum_support (fun p => finrank ℂ (U.space p)) (G.rank_zero U)]
  exact Finset.sum_congr rfl fun v _ => (G.assembled_rank U v).symm

theorem weight_eq (θ : Q.V → ℤ) (U : Subrep G.lift) :
    supportWeight G.vector (fun p => θ p.1) U = weight θ (G.assemble U) := by
  rw [supportWeight, weight, G.sum_support
    (fun p => θ p.1 * (finrank ℂ (U.space p) : ℤ))
      (fun p hp => by rw [G.rank_zero U p hp]; simp)]
  simp only [G.assembled_rank, Nat.cast_sum, Finset.mul_sum]

theorem total_eq : supportTotalDimension G.vector = ∑ v, d v := by
  rw [supportTotalDimension,G.sum_support (fun p => G.vector p) (fun _ h => h)]
  simp only [vector_apply, G.sum_finrank]

theorem lift_stable {θ : Q.V → ℤ} (hR : Stable θ R) :
    FiniteSupportStable G.vector (fun p => θ p.1) G.lift := by
  constructor
  · rw [supportBalance, G.sum_support (fun p => θ p.1 * (G.vector p : ℤ))
      (fun p hp => by simp [hp])]
    simp only [vector_apply, ← Finset.mul_sum, ← Nat.cast_sum, G.sum_finrank]
    exact hR.1
  · intro U hn hp
    rw [G.weight_eq]
    rw [G.size_eq U] at hn
    rw [G.size_eq U, G.total_eq] at hp
    exact hR.2 _ hn hp

def stableIndex [Fintype Q.A] {θ : Q.V → ℤ} (hR : Stable θ R) (hn : Normal G.vector) :
    Index Q w θ d :=
  ⟨G.vector, hn, G.pushforward,
    (TorusLocalization.nonempty_iff Q w θ G.vector).mpr ⟨G.lift,G.lift_stable hR⟩⟩

end TorusLocalization.Grading
