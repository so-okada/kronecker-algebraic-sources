import KroneckerBLMMRTowerPath
import KroneckerBLMMRTowerCompact

/-!
# Partial flags over a coprime stable quotient

Every cut can be reached by adding lines, up to gaps between successive
labels. This yields compactness, local sections and projective bundle
charts at every step without any assumption about good covers.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {R : Finset Label} {K : Cut} {t : Bool}

private def ReadyRel (m : ℕ) (R : Finset Label) (s : Setoid (Rep m R)) : Prop :=
  CompactSpace (Quotient s) ∧
    ∀ x : Quotient s, ∃ U : Set (Quotient s), IsOpen U ∧ x ∈ U ∧
      ∃ a : U → Rep m R, Continuous a ∧ ∀ y, Quotient.mk s (a y) = y.val

theorem partial_ready (m : ℕ) (hr : R.Nonempty) (hc : (size true R).Coprime (size false R))
    (H : Cut) : Ready m R H := by
  obtain ⟨J,hj,h⟩ := along_cuts (R := R) (P := Ready m R) (ready_zero m hr hc)
    (fun _ _ i hi h => (h.step hr i hi).1) H
  change ReadyRel m R (rel m R H)
  rw [← partial_of_tail m hj]
  exact h

theorem projective_bundle (m : ℕ) (hr : R.Nonempty)
    (hc : (size true R).Coprime (size false R)) (i : Rest R K t) (hi : First i) :
    Bundle m i :=
  ((partial_ready m hr hc K).step hr i hi).2

end BLMMRPrimitive.Flags.Tower
end
