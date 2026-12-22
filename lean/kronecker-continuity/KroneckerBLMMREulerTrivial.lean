import KroneckerBLMMREulerAtlas

/-!
# Restricting product charts to intersections

An index in a nonempty family provides the chart to restrict. The
restriction uses only containment in the patch, so the intersection
and the fibre may both be empty.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    {U V : Set X}

private def restrictFirst (h : V ⊆ U) : {z : U × F // z.1.val ∈ V} ≃ₜ (V × F) where
  toFun z := (⟨z.val.1.val, z.property⟩, z.val.2)
  invFun z := ⟨(⟨z.1.val, h z.1.property⟩, z.2), z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.fst.subtypeVal.subtype_mk _).prodMk
    continuous_subtypeVal.snd
  continuous_invFun := ((continuous_fst.subtypeVal.subtype_mk _).prodMk
    continuous_snd).subtype_mk _

/-- A product chart commuting with projection restricts over any subset. -/
def restrictPatch (f : Y → X) (h : V ⊆ U) (e : (f ⁻¹' U : Set Y) ≃ₜ (U × F))
    (he : ∀ y, (e y).1.val = f y.val) : (f ⁻¹' V : Set Y) ≃ₜ (V × F) := by
  let d := KingDimcaExperiment.subsetPreimageHomeomorph (f ⁻¹' U) (f ⁻¹' V)
    (Set.preimage_mono h)
  have hh (y : (f ⁻¹' U : Set Y)) : f y.val ∈ V ↔ (e y).1.val ∈ V := by rw [he]
  let sub : {y : (f ⁻¹' U : Set Y) // f y.val ∈ V} ≃ₜ {z : U × F // z.1.val ∈ V} :=
    Homeomorph.subtype (p := fun y : (f ⁻¹' U : Set Y) => f y.val ∈ V)
      (q := fun z : U × F => z.1.val ∈ V) e hh
  exact d.symm.trans (sub.trans (restrictFirst (F := F) h))

theorem LocalProduct.of_patches (A : GoodAtlas X) (f : Y → X) (hf : Continuous f)
    (e : ∀ i, (f ⁻¹' A.patch i : Set Y) ≃ₜ (A.patch i × F))
    (he : ∀ i y, (e i y).1.val = f y.val) : LocalProduct X Y F := by
  refine ⟨A, f, hf, ?_⟩
  rintro s ⟨i, hi⟩
  have h : (⋂ j ∈ s, A.patch j : Set X) ⊆ A.patch i := Set.iInter₂_subset i hi
  exact ⟨restrictPatch f h (e i) (he i)⟩

end BLMMRPrimitive.Flags
end
