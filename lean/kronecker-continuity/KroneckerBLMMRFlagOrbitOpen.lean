import KroneckerBLMMRFlagOrbitMap
import KroneckerBLMMRFlagSplitArrows

/-!
# Openness of the filtered orbit map

A fixed change of coordinates acts continuously on all arrow tuples.
On a saturated locus it carries every point into its own orbit.
Pulling back an open set by such changes supplies open neighbourhoods
of all points in its saturation.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Topology

variable {m : ℕ} {R : Finset Label} {U : Set (Blocks m R R)}
    (g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t)

/-- Change the source and sink bases for every arrow simultaneously. -/
def changeCoordinates (A : Blocks m R R) : Blocks m R R :=
  fun j i k => LinearMap.toMatrix'
    ((g false).toLinearMap.comp ((arrowMap A j).comp (g true).symm.toLinearMap)) k i

theorem arrowMap_changeCoordinates (A : Blocks m R R) (j : Fin m) (x : Fibre R true) :
    arrowMap (changeCoordinates g A) j x = g false (arrowMap A j ((g true).symm x)) := by
  let f := (g false).toLinearMap.comp ((arrowMap A j).comp (g true).symm.toLinearMap)
  change Matrix.toLin' (LinearMap.toMatrix' f) x = f x
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']

private theorem column_entry (A : Blocks m R R) (j : Fin m) (i : ↥(part true R))
    (k : ↥(part false R)) :
    A j i k = arrowMap A j (fun l => if l = i then 1 else 0) k := by
  simp [arrowMap_apply, mul_ite]

theorem continuous_changeCoordinates (m : ℕ) :
    Continuous (changeCoordinates g (m := m)) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  let x : Fibre R true := (g true).symm (fun l => if l = i then 1 else 0)
  have ha : Continuous (fun A : Blocks m R R => arrowMap A j x) := by
    apply continuous_pi
    intro v
    simp only [arrowMap_apply]
    apply continuous_finsetSum
    intro l _
    have h : Continuous (fun A : Blocks m R R => A j l v) := by fun_prop
    exact h.mul continuous_const
  have hb : Continuous (fun A : Blocks m R R => g false (arrowMap A j x)) :=
    (g false).toLinearMap.continuous_of_finiteDimensional.comp ha
  have hc (A : Blocks m R R) :
      changeCoordinates g A j i k = g false (arrowMap A j x) k := by
    rw [column_entry (changeCoordinates g A) j i k, arrowMap_changeCoordinates]
  simp only [hc]
  exact (continuous_apply k).comp hb

theorem iso_changeCoordinates
    (hg : ∀ t i x, g t x ∈ stepSpace R t i ↔ x ∈ stepSpace R t i) (A : Blocks m R R) :
    FilteredIso A (changeCoordinates g A) := by
  refine ⟨g, hg, ?_⟩
  intro j x
  rw [arrowMap_changeCoordinates, LinearEquiv.symm_apply_apply]

theorem changeCoordinates_eq {A B : Blocks m R R}
    (he : ∀ j x, g false (arrowMap A j x) = arrowMap B j (g true x)) :
    changeCoordinates g A = B := by
  funext j i k
  rw [column_entry (changeCoordinates g A), column_entry B,
    arrowMap_changeCoordinates, he, LinearEquiv.apply_symm_apply]

/-- The quotient map on a saturated locus is open in the relative topology. -/
theorem isOpenMap_orbit (hs : Saturated U) : IsOpenMap (Quotient.mk (orbitRel U)) := by
  intro V hv
  have hq : IsQuotientMap (Quotient.mk (orbitRel U)) := isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro A ha
  obtain ⟨B, hb, he⟩ := ha
  have hi : FilteredIso A.val B.val := Quotient.exact he.symm
  obtain ⟨f, hf, har⟩ := hi
  let F : U → U := fun X =>
    ⟨changeCoordinates f X.val, hs (iso_changeCoordinates f hf X.val) X.property⟩
  have hc : Continuous F :=
    ((continuous_changeCoordinates f m).comp continuous_subtypeVal).subtype_mk _
  have hAB : F A = B := Subtype.ext (changeCoordinates_eq f har)
  refine ⟨F ⁻¹' V, ?_, hv.preimage hc, ?_⟩
  · intro X hx
    refine ⟨F X, hx, ?_⟩
    apply Quotient.sound
    exact (iso_changeCoordinates f hf X.val).symm
  · change F A ∈ V
    rw [hAB]
    exact hb

end BLMMRPrimitive.Flags
end
