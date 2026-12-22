import KroneckerBLMMRFlagOrbits
import KroneckerBLMMRFlagLoci

/-!
# Stability under filtered isomorphisms

Pulling a subspace back along a filtered isomorphism preserves the
dimension of its intersection with each flag step. Hence the jump
labels and all slope tests on invariant pairs are unchanged.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {R : Finset Label} {A B : Blocks m R R}

theorem FilteredIso.symm (h : FilteredIso A B) : FilteredIso B A := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun t => (g t).symm, ?_, ?_⟩
  · intro t i x
    simpa only [LinearEquiv.apply_symm_apply] using (hg t i ((g t).symm x)).symm
  · intro e x
    apply (g false).injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]

theorem jumpSet_comap {t : Bool} (g : Fibre R t ≃ₗ[ℂ] Fibre R t)
    (hg : ∀ i x, g x ∈ stepSpace R t i ↔ x ∈ stepSpace R t i)
    (U : Submodule ℂ (Fibre R t)) :
    jumpSet t R (U.comap g.toLinearMap) = jumpSet t R U := by
  let V := U.comap g.toLinearMap
  let rk (W : Submodule ℂ (Fibre R t)) (i : ℕ) :=
    finrank ℂ (W ⊓ stepSpace R t i : Submodule ℂ (Fibre R t))
  have hr (i : ℕ) : rk V i = rk U i := by
    let P : Submodule ℂ (Fibre R t) := U ⊓ stepSpace R t i
    have hp : V ⊓ stepSpace R t i = P.comap g.toLinearMap := by
      ext x
      change (g x ∈ U ∧ x ∈ stepSpace R t i) ↔ (g x ∈ U ∧ g x ∈ stepSpace R t i)
      rw [hg]
    have he := g.finrank_map_eq (P.comap g.toLinearMap)
    rw [Submodule.map_comap_eq_of_surjective (f := g.toLinearMap) g.surjective] at he
    unfold rk
    rw [hp]
    exact he.symm
  unfold jumpSet
  apply Finset.filter_congr
  rintro ⟨b, k⟩ _
  cases k with
  | zero =>
    change finrank ℂ (V ⊓ ⊥ : Submodule ℂ (Fibre R t)) < rk V 0 ↔
      finrank ℂ (U ⊓ ⊥ : Submodule ℂ (Fibre R t)) < rk U 0
    have hz (W : Submodule ℂ (Fibre R t)) : finrank ℂ (W ⊓ ⊥ : Submodule ℂ (Fibre R t)) = 0 :=
      Submodule.finrank_eq_zero.mpr (inf_eq_right.mpr bot_le)
    rw [hz V, hz U, hr]
  | succ k =>
    change rk V k < rk V (k+1) ↔ rk U k < rk U (k+1)
    rw [hr, hr]

theorem FilteredIso.pull (h : FilteredIso A B) {U : Spaces R}
    (hi : Invariant B U) (hn : U ≠ ⊥) (hp : U ≠ ⊤) :
    ∃ V : Spaces R, Invariant A V ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ jumps V = jumps U := by
  obtain ⟨g, hg, he⟩ := h
  let V : Spaces R := fun t => (U t).comap (g t).toLinearMap
  have hj : jumps V = jumps U := by
    unfold jumps V
    rw [jumpSet_comap (g false) (hg false), jumpSet_comap (g true) (hg true)]
  refine ⟨V, ?_, ?_, ?_, hj⟩
  · intro e x hx
    change g false (arrowMap A e x) ∈ U false
    rw [he]
    exact hi e (g true x) hx
  · intro hv
    apply hn
    funext t
    apply Submodule.finrank_eq_zero.mp
    rw [← size_jumps U t, ← hj, hv, size_jumps]
    simp
  · intro hv
    rw [hv, jumps_top] at hj
    exact jumps_proper hp hj.symm

theorem slopeStable_iso (h : FilteredIso A B) (w : Label → ℚ) (x : ℚ) :
    SlopeStable w x A ↔ SlopeStable w x B := by
  have transfer {C D : Blocks m R R} (f : FilteredIso C D) (hs : SlopeStable w x C) :
      SlopeStable w x D := by
    intro U hi hn hp
    obtain ⟨V, hv, hn', hp', hj⟩ := f.pull hi hn hp
    rw [← hj]
    exact hs V hv hn' hp'
  exact ⟨transfer h, transfer h.symm⟩

end BLMMRPrimitive.Flags
end
