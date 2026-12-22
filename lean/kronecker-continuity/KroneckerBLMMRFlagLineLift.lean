import KroneckerBLMMRFlagExtensions

/-!
# Choosing block representatives of extension coordinates

A linear section of the quotient map lifts the coordinate vectors
of the extension space. The construction includes rank zero.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem line_lift {m : ℕ} {S T : Finset Label} (B : Blocks m S S) (C : Blocks m T T) :
    ∃ f : (Fin (Module.finrank ℂ (ExtensionSpace B C)) → ℂ) →ₗ[ℂ] Blocks m S T,
      Function.Bijective ((extensionClass B C).comp f) := by
  have hq : Function.Surjective (extensionClass B C) :=
    (LinearMap.range (coboundary B C)).mkQ_surjective
  obtain ⟨s,hs⟩ := (extensionClass B C).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let e := (Module.finBasis ℂ (ExtensionSpace B C)).equivFun.symm
  refine ⟨s.comp e.toLinearMap, ?_⟩
  have he : (extensionClass B C).comp (s.comp e.toLinearMap) = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hs (e x)
  rw [he]
  exact e.bijective

end BLMMRPrimitive.Flags
