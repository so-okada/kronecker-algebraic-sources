import KingWalterSliceLinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Analytic inversion of the slice equation

Use the derivative computation of KingWalterSliceLinear at zero.
The analytic inverse has two local inverse identities. The left
identity also permits comparison with inverses on invariant subspaces.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Filter
open scoped Topology ContDiff

theorem analytic_quadratic_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E →L[ℂ] E) :
    ∃ r : E → E, ContDiffAt ℂ ω r 0 ∧ r 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, r x + B (r x) (r x) = x) ∧
      (∀ᶠ x in 𝓝 0, r (x + B x x) = x) := by
  let f : E → E := fun x => x + B x x
  let I := ContinuousLinearMap.id ℂ E
  have hd : HasStrictFDerivAt I I 0 := I.hasStrictFDerivAt
  have hb : HasStrictFDerivAt (fun x => B x x) (0 : E →L[ℂ] E) 0 := by
    have he : B.precompR E (I 0) I + B.precompL E I (I 0) = 0 := by
      ext x
      simp [I]
    rw [← he]
    exact B.hasStrictFDerivAt_of_bilinear hd hd
  have h : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) 0 := by
    have h' := hd.add hb
    rw [add_zero] at h'
    exact h'
  have ha : ContDiffAt ℂ ω f 0 :=
    (contDiff_id.add (B.contDiff.clm_apply contDiff_id)).contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hz : f 0 = 0 := by simp [f]
  have hs := ha.to_localInverse h.hasFDerivAt hn
  have hv := h.eventually_right_inverse
  have he := h.localInverse_apply_image
  rw [hz] at hs hv he
  exact ⟨h.localInverse f (ContinuousLinearEquiv.refl ℂ E) 0, hs, he, hv,
    h.eventually_left_inverse⟩

end BLMMRPrimitive.Flags
end
