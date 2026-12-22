import KroneckerBLMMRTowerBijective
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Changes of basis and stabilizers at the central stable locus

Pullback through the two changes of basis preserves dimensions and
invariance. For a stabilizer, an eigenvector on either nonempty arm
forces subtraction of its eigenvalue to vanish on both arms.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower
open Module

variable {m : ℕ} {R : Finset Label}

theorem central_change (g : Gauge R) (A : Rep m R) :
    CentralStable (changeCoordinates g A.val) := by
  intro U hi hn hp
  let V : Spaces R := fun t => (U t).comap (g t).toLinearMap
  have hv : Invariant A.val V := by
    intro j x hx
    have hy := hi j (g true x) hx
    rw [arrowMap_changeCoordinates, LinearEquiv.symm_apply_apply] at hy
    exact hy
  have hr (t : Bool) : finrank ℂ (V t) = finrank ℂ (U t) := by
    have h := (g t).finrank_map_eq ((U t).comap (g t).toLinearMap)
    rw [Submodule.map_comap_eq_of_surjective (f := (g t).toLinearMap) (g t).surjective] at h
    exact h.symm
  have hn' : V ≠ ⊥ := by
    intro he
    apply hn
    funext t
    apply Submodule.finrank_eq_zero.mp
    rw [← hr, he]
    change finrank ℂ (⊥ : Submodule ℂ (Fibre R t)) = 0
    simp
  have hp' : V ≠ ⊤ := by
    intro he
    apply hp
    funext t
    apply Submodule.eq_top_of_finrank_eq
    rw [← hr, he]
    change finrank ℂ (⊤ : Submodule ℂ (Fibre R t)) = finrank ℂ (Fibre R t)
    rw [finrank_top]
  have hs := A.property V hv hn' hp'
  rw [slopeNumerator, hr true, hr false] at hs
  exact hs

theorem central_scalar (hr : R.Nonempty) (A : Rep m R) (g : Gauge R)
    (h : Inter g A.val A.val) : ∃ c : ℂ, c ≠ 0 ∧ ∀ t x, g t x = c • x := by
  obtain ⟨i,hi⟩ := hr
  let : Nonempty ↥(part i.1 R) := ⟨⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (g i.1).toLinearMap
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have he : g i.1 x = c • x := hx.apply_eq_smul
  have hn : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he
    exact hx.2 ((g i.1).injective (he.trans (map_zero (g i.1)).symm))
  let f (t : Bool) : Fibre R t →ₗ[ℂ] Fibre R t := (g t).toLinearMap - c • LinearMap.id
  have hf (t : Bool) (y : Fibre R t) : f t y = g t y - c • y := rfl
  have hi' : ∀ j y, f false (arrowMap A.val j y) = arrowMap A.val j (f true y) := by
    intro j y
    rw [hf, hf, h j y, map_sub, map_smul]
  have hz : ∀ t, f t = 0 := by
    by_contra hne
    have hinj := (central_bijective A A f hne hi' i.1).1
    apply hx.2
    apply hinj
    rw [hf, he, sub_self, map_zero]
  refine ⟨c, hn, ?_⟩
  intro t y
  apply sub_eq_zero.mp
  rw [← hf, hz t, LinearMap.zero_apply]

end BLMMRPrimitive.Flags.Tower
end
