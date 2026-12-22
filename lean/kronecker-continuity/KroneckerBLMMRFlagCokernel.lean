import KroneckerBLMMRFlagExtensions

/-!
# Completing the coboundary to an isomorphism

A choice of lifts of quotient coordinates completes the coboundary
to a bijection exactly when the coboundary is injective and the
coordinates give a bijection onto the extension space.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m n : ℕ} {S T : Finset Label}
    (B : Blocks m S S) (C : Blocks m T T) (f : (Fin n → ℂ) →ₗ[ℂ] Blocks m S T)

def combined : (Changes S T × (Fin n → ℂ)) →ₗ[ℂ] Blocks m S T :=
  (coboundary B C).coprod f

theorem combined_apply (z : Changes S T) (x : Fin n → ℂ) :
    combined B C f (z, x) = coboundary B C z + f x := rfl

theorem extension_combined (z : Changes S T) (x : Fin n → ℂ) :
    extensionClass B C (combined B C f (z, x)) = (extensionClass B C).comp f x := by
  have hz : extensionClass B C (coboundary B C z) = 0 :=
    (extension_zero B C _).mpr ⟨z, rfl⟩
  rw [combined_apply, map_add, hz, zero_add, LinearMap.comp_apply]

theorem combined_bijective_iff :
    Function.Bijective (combined B C f) ↔
      Function.Injective (coboundary B C) ∧ Function.Bijective ((extensionClass B C).comp f) := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro z w h
      have he : combined B C f (z, 0) = combined B C f (w, 0) := by
        rw [combined_apply, combined_apply, h]
      exact congrArg Prod.fst (hi he)
    · intro x y h
      have hz : extensionClass B C (f x - f y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr h
      obtain ⟨z, hz'⟩ := (extension_zero B C _).mp hz
      have he : combined B C f (0, x) = combined B C f (z, y) := by
        rw [combined_apply, combined_apply, map_zero, zero_add, hz', sub_add_cancel]
      exact congrArg Prod.snd (hi he)
    · intro q
      obtain ⟨u, hu⟩ := (LinearMap.range (coboundary B C)).mkQ_surjective q
      obtain ⟨⟨z, x⟩, hx⟩ := hs u
      exact ⟨x, (extension_combined B C f z x).symm.trans
        ((congrArg (extensionClass B C) hx).trans hu)⟩
  · rintro ⟨hc, hi, hs⟩
    constructor
    · rintro ⟨z, x⟩ ⟨w, y⟩ h
      have he := congrArg (extensionClass B C) h
      rw [extension_combined, extension_combined] at he
      have hxy : x = y := hi he
      subst y
      rw [combined_apply, combined_apply] at h
      exact Prod.ext (hc (add_right_cancel h)) rfl
    · intro u
      obtain ⟨x, hx⟩ := hs (extensionClass B C u)
      have hz : extensionClass B C (u - f x) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hx.symm
      obtain ⟨z, hz'⟩ := (extension_zero B C _).mp hz
      exact ⟨(z, x), by rw [combined_apply, hz', sub_add_cancel]⟩

end BLMMRPrimitive.Flags
end
