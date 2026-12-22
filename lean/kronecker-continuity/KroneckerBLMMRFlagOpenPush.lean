import KroneckerBLMMRFlagOpenQuiver

/-!
# Realizing a flag dimension profile by a subrepresentation

Each step vertex has a single arrow into a central vertex. Its subspace
can therefore be chosen independently inside the prescribed intersection.
The choice works in dimension zero as well.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module
open KroneckerFiniteQuiverHom (Space)

private theorem choose_step_space {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (U P : Submodule ℂ E) {n : ℕ}
    (h : n ≤ finrank ℂ (U ⊓ P : Submodule ℂ E)) :
    ∃ W : Submodule ℂ P, finrank ℂ W = n ∧ ∀ x : P, x ∈ W → x.val ∈ U := by
  have hn : finrank ℂ (Fin n → ℂ) ≤ finrank ℂ (U ⊓ P : Submodule ℂ E) := by
    rw [finrank_pi, Fintype.card_fin]
    exact h
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp hn
  let k : (Fin n → ℂ) →ₗ[ℂ] P :=
    (Submodule.inclusion (show U ⊓ P ≤ P from inf_le_right)).comp j
  have hk : Function.Injective k := by
    intro x y he
    apply hj
    apply Subtype.ext
    exact congrArg (fun z : P => z.val) he
  refine ⟨LinearMap.range k, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hk, finrank_pi, Fintype.card_fin]
  · rintro _ ⟨x, rfl⟩
    exact (j x).property.1

theorem subrep_of_profile {m : ℕ} {R : Finset Label} (θ : Parameter) (A : Blocks m R R)
    (e : TestVertex θ → ℕ) (h : TestProfile θ A e) :
    testFamily θ A ∈ KingDimcaExperiment.subrepDimensionLocus
      (testSource m θ) (testTarget m θ) (testDim θ R) e := by
  obtain ⟨U, hu, hr, hs⟩ := h
  choose W hw hU using fun i : ↥θ.steps =>
    choose_step_space (U i.val.1) (stepSpace R i.val.1 i.val.2) (hs i)
  let P : ∀ v : TestVertex θ, Submodule ℂ (Space (testDim θ R v)) := fun
    | .inl t => (U t).map (centralEquiv R t).toLinearMap
    | .inr i => (W i).map (stepEquiv R i.val.1 i.val.2).toLinearMap
  refine ⟨⟨P, ?_⟩, ?_⟩
  · rintro (a | i) x hx
    · change x ∈ (U true).map (centralEquiv R true).toLinearMap at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨arrowMap A a y, hu a y hy, (test_central θ A a y).symm⟩
    · change x ∈ (W i).map (stepEquiv R i.val.1 i.val.2).toLinearMap at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y.val, hU i y hy, (test_step θ A i y).symm⟩
  · rintro (t | i)
    · exact ((centralEquiv R t).finrank_map_eq (U t)).trans (hr t)
    · exact ((stepEquiv R i.val.1 i.val.2).finrank_map_eq (W i)).trans (hw i)

end BLMMRPrimitive.Flags
