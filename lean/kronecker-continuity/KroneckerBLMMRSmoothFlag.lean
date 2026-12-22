import KroneckerBLMMRSmoothOrbit
import KroneckerBLMMRFlagSections

/-! # The analytic slice equations for complete flags -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R : Finset Label}

theorem arrow_add (A B : Blocks m R R) (j : Fin m) (x : Fibre R true) :
    arrowMap (A+B) j x = arrowMap A j x + arrowMap B j x := by
  funext i
  simp only [arrowMap_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem arrow_smul (c : ℂ) (A : Blocks m R R) (j : Fin m) (x : Fibre R true) :
    arrowMap (c • A) j x = c • arrowMap A j x := by
  funext i
  simp only [arrowMap_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

def changeLinear (m : ℕ) (g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t) :
    Blocks m R R →L[ℂ] Blocks m R R :=
  LinearMap.toContinuousLinearMap
    { toFun := changeCoordinates g
      map_add' := by
        intro A B
        apply offMap_ext
        intro j x
        change arrowMap (changeCoordinates g (A + B)) j x =
          arrowMap (changeCoordinates g A + changeCoordinates g B) j x
        rw [arrowMap_changeCoordinates, arrow_add, map_add, arrow_add,
          arrowMap_changeCoordinates, arrowMap_changeCoordinates]
      map_smul' := by
        intro c A
        apply offMap_ext
        intro j x
        change arrowMap (changeCoordinates g (c • A)) j x =
          arrowMap (c • changeCoordinates g A) j x
        rw [arrowMap_changeCoordinates, arrow_smul, map_smul, arrow_smul,
          arrowMap_changeCoordinates] }

def filteredEquations {θ : Parameter} {D : Set (Blocks m R R)}
    (hr : R.Nonempty) (hd : IsOpen D) (hs : Saturated D) (hst : ∀ A ∈ D, θ.Stable A) :
    OrbitEquations (Changes R R) (Quotient.mk (orbitRel D)) where
  opened := hd
  projection := isOpenQuotientMap_orbit hs
  pair := paired m R
  unit := unitChange R
  nonzero := unitChange_ne hr
  difference := paired_unit
  scalar a := paired_kernel_scalar (hst _ a.property)
  same a b := by
    have he : Quotient.mk (orbitRel D) a = Quotient.mk (orbitRel D) b ↔ FilteredIso a.val b.val :=
      ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
    rw [he,stable_iso_iff_kernel hr (hst _ a.property) (hst _ b.property)]
    simp only [paired_eq_zero]
  move a b hab := by
    have hi : FilteredIso a.val b.val := Quotient.exact hab
    obtain ⟨g,hg,h⟩ := hi
    refine ⟨changeLinear m g,changeCoordinates_eq g h,?_⟩
    intro z
    have hz := iso_changeCoordinates g hg z.val
    exact ⟨hs hz z.property, Eq.symm (Quotient.sound hz)⟩

end BLMMRPrimitive.Flags
end
