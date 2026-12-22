import KroneckerBLMMRFlagOpenTest
import KroneckerBLMMRFlagCentral
import StableLocusOpen

/-!
# A finite quiver testing ranks in the induced filtrations

Each requested flag step contributes a vertex and a fixed inclusion
into its central space. The Kronecker arrows are the only varying
matrices. This gives a continuous family in the coordinates used by
the closed subrepresentation loci.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module KroneckerRingQuiverFamilies
open KroneckerFiniteQuiverHom (Space)

abbrev TestArrow (m : ℕ) (θ : Parameter) := Fin m ⊕ ↥θ.steps

def testSource (m : ℕ) (θ : Parameter) : TestArrow m θ → TestVertex θ
  | .inl _ => .inl true
  | .inr i => .inr i

def testTarget (m : ℕ) (θ : Parameter) : TestArrow m θ → TestVertex θ
  | .inl _ => .inl false
  | .inr i => .inl i.val.1

def testDim (θ : Parameter) (R : Finset Label) : TestVertex θ → ℕ
  | .inl t => size t R
  | .inr i => finrank ℂ (stepSpace R i.val.1 i.val.2)

def stepEquiv (R : Finset Label) (t : Bool) (k : ℕ) :
    stepSpace R t k ≃ₗ[ℂ] Space (finrank ℂ (stepSpace R t k)) :=
  (Module.finBasis ℂ (stepSpace R t k)).equivFun

private def stepInclusion (R : Finset Label) (t : Bool) (k : ℕ) :
    Space (finrank ℂ (stepSpace R t k)) →ₗ[ℂ] Space (size t R) :=
  (centralEquiv R t).toLinearMap.comp
    ((stepSpace R t k).subtype.comp (stepEquiv R t k).symm.toLinearMap)

def testFamily (θ : Parameter) {m : ℕ} {R : Finset Label} (A : Blocks m R R) :
    Family (testSource m θ) (testTarget m θ) (testDim θ R) ℂ :=
  fun
    | .inl e => LinearMap.toMatrix' (centralPair A e)
    | .inr i => LinearMap.toMatrix' (stepInclusion R i.val.1 i.val.2)

variable {m : ℕ} {R : Finset Label}

theorem test_central (θ : Parameter) (A : Blocks m R R) (e : Fin m) (x : Fibre R true) :
    (toRepresentation (testSource m θ) (testTarget m θ) (testDim θ R)
      (testFamily θ A)).arrow (.inl e) (centralEquiv R true x) =
      centralEquiv R false (arrowMap A e x) := by
  change Matrix.toLin' (LinearMap.toMatrix' (centralPair A e)) (centralEquiv R true x) = _
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix', centralPair_apply]

theorem test_step (θ : Parameter) (A : Blocks m R R) (i : ↥θ.steps)
    (x : stepSpace R i.val.1 i.val.2) :
    (toRepresentation (testSource m θ) (testTarget m θ) (testDim θ R)
      (testFamily θ A)).arrow (.inr i) (stepEquiv R i.val.1 i.val.2 x) =
      centralEquiv R i.val.1 x.val := by
  change Matrix.toLin' (LinearMap.toMatrix' (stepInclusion R i.val.1 i.val.2))
    (stepEquiv R i.val.1 i.val.2 x) = _
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
  change centralEquiv R i.val.1
    ((stepEquiv R i.val.1 i.val.2).symm (stepEquiv R i.val.1 i.val.2 x)).val = _
  rw [LinearEquiv.symm_apply_apply]

private theorem continuous_central_entry (e : Fin m) (x : Space (size true R))
    (j : Fin (size false R)) : Continuous (fun A : Blocks m R R => centralPair A e x j) := by
  let k : ↥(part false R) := (part false R).equivFin.symm j
  let y := (centralEquiv R true).symm x
  change Continuous (fun A : Blocks m R R => arrowMap A e y k)
  simp only [arrowMap_apply]
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun A : Blocks m R R => A e i k) := by fun_prop
  exact h.mul continuous_const

theorem continuous_testFamily (θ : Parameter) {m : ℕ} {R : Finset Label} :
    Continuous (testFamily θ (m := m) (R := R)) := by
  apply continuous_pi
  rintro (e | i)
  · change Continuous (fun A : Blocks m R R => LinearMap.toMatrix' (centralPair A e))
    apply continuous_matrix
    intro j k
    simp only [LinearMap.toMatrix'_apply]
    exact continuous_central_entry e _ j
  · change Continuous (fun _ : Blocks m R R =>
      LinearMap.toMatrix' (stepInclusion R i.val.1 i.val.2))
    exact continuous_const

end BLMMRPrimitive.Flags
end
