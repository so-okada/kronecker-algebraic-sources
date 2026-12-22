import KroneckerBLMMRFlagOpenQuiver

/-!
# From subrepresentations to flag dimensions

The central vertices recover an invariant pair in the original coordinates.
At a step vertex the inclusion embeds the pulled-back subspace into the
intersection with the corresponding central subspace.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

private theorem pull_rank {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] (g : E ≃ₗ[ℂ] F) (W : Submodule ℂ F) :
    finrank ℂ (W.comap g.toLinearMap) = finrank ℂ W := by
  have h := g.finrank_map_eq (W.comap g.toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective (f := g.toLinearMap) g.surjective] at h
  exact h.symm

private theorem pull_step_rank {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [FiniteDimensional ℂ E]
    (U P : Submodule ℂ E) (g : P ≃ₗ[ℂ] F) (W : Submodule ℂ F)
    (h : ∀ y : P, g y ∈ W → y.val ∈ U) :
    finrank ℂ W ≤ finrank ℂ (U ⊓ P : Submodule ℂ E) := by
  let V := W.comap g.toLinearMap
  let f : V →ₗ[ℂ] (U ⊓ P : Submodule ℂ E) :=
    { toFun := fun x => ⟨x.val.val, h x.val x.property, x.val.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (U ⊓ P : Submodule ℂ E) => z.val) he
  rw [← pull_rank g W]
  exact LinearMap.finrank_le_finrank_of_injective hf

theorem profile_of_subrep {m : ℕ} {R : Finset Label} (θ : Parameter)
    (A : Blocks m R R) (e : TestVertex θ → ℕ)
    (h : testFamily θ A ∈ KingDimcaExperiment.subrepDimensionLocus
      (testSource m θ) (testTarget m θ) (testDim θ R) e) :
    TestProfile θ A e := by
  obtain ⟨W, hw⟩ := h
  let U : Spaces R := fun t => (W.space (.inl t)).comap (centralEquiv R t).toLinearMap
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i x hx
    have hi := W.invariant (.inl i) (centralEquiv R true x) hx
    rw [test_central θ A i x] at hi
    exact hi
  · intro t
    exact (pull_rank (centralEquiv R t) (W.space (.inl t))).trans (hw (.inl t))
  · intro i
    rw [← hw (.inr i)]
    refine pull_step_rank (U i.val.1) (stepSpace R i.val.1 i.val.2)
      (stepEquiv R i.val.1 i.val.2) (W.space (.inr i)) ?_
    intro x hx
    have hi := W.invariant (.inr i) (stepEquiv R i.val.1 i.val.2 x) hx
    rw [test_step θ A i x] at hi
    exact hi

end BLMMRPrimitive.Flags
