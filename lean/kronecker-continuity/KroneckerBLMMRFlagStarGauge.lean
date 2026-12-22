import KroneckerBLMMRFlagOrbits
import KroneckerBLMMRFlagStarModel
import KroneckerBLMMRFlagStarWeight
import KroneckerBLMMRFlagFilteredQR
import KroneckerBLMMRTowerBijective

/-!
# Aligned representatives of the auxiliary quiver

Rotate each central matrix in a change of basis by the ordered QR
decomposition. The resulting central maps preserve the coordinate
flags and the images of all the leg arrows lie in their prescribed
steps. No continuous choice of the rotations is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace BLMMRPrimitive.Flags
open KroneckerRingQuiverFamilies KingWalterExperiment
open KroneckerFiniteQuiverHom (Space)
open scoped Matrix

private def unitLinear {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Space n ≃ₗ[ℂ] Space n where
  toLinearMap := Matrix.toLin' g.val
  invFun := g.inv.mulVec
  left_inv := by
    intro x
    change g.inv.mulVec (g.val.mulVec x) = x
    rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]
  right_inv := by
    intro x
    change g.val.mulVec (g.inv.mulVec x) = x
    rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec]

variable {m : ℕ} {θ : Parameter} {R : Finset Label}

abbrev StarGauge (θ : Parameter) (R : Finset Label) := Gauge (testDim θ R) ℂ

def onCentre (g : StarGauge θ R) (t : Bool) : Fibre R t ≃ₗ[ℂ] Fibre R t :=
  ((centralEquiv R t).trans (unitLinear (g (.inl t)))).trans (centralEquiv R t).symm

private theorem gauge_arrow (M : StarFamily m θ R) (g : StarGauge θ R)
    (e : TestArrow m θ) (x : Space (testDim θ R (testSource m θ e))) :
    (starRep (gauge (testSource m θ) (testTarget m θ) (testDim θ R) g M)).arrow e
      (unitLinear (g (testSource m θ e)) x) =
      unitLinear (g (testTarget m θ e)) ((starRep M).arrow e x) := by
  let N := gauge (testSource m θ) (testTarget m θ) (testDim θ R) g M
  have he := (gauge_eq_iff (testSource m θ) (testTarget m θ) (testDim θ R) g M N).mp rfl e
  change (N e).mulVec ((g (testSource m θ e)).val.mulVec x) =
    (g (testTarget m θ e)).val.mulVec ((M e).mulVec x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]

theorem aligned_action (A : Blocks m R R) (g : StarGauge θ R)
    (hg : ∀ t k x, x ∈ stepSpace R t k → onCentre g t x ∈ stepSpace R t k) :
    let M := gauge (testSource m θ) (testTarget m θ) (testDim θ R) g (testFamily θ A)
    Aligned M ∧ FilteredIso A (extract M) := by
  intro M
  constructor
  · intro i x
    obtain ⟨y,rfl⟩ := (unitLinear (g (.inr i))).surjective x
    obtain ⟨z,rfl⟩ := (stepEquiv R i.val.1 i.val.2).surjective y
    have h := gauge_arrow (testFamily θ A) g (.inr i) (stepEquiv R i.val.1 i.val.2 z)
    have hz : (starRep (testFamily θ A)).arrow (.inr i) (stepEquiv R i.val.1 i.val.2 z) =
        centralEquiv R i.val.1 z.val := test_step θ A i z
    have he : (starRep M).arrow (.inr i)
        (unitLinear (g (.inr i)) (stepEquiv R i.val.1 i.val.2 z)) =
          unitLinear (g (.inl i.val.1)) (centralEquiv R i.val.1 z.val) :=
      h.trans (congrArg (unitLinear (g (.inl i.val.1))) hz)
    rw [he]
    exact hg i.val.1 i.val.2 z.val z.property
  · refine ⟨onCentre g, fun t k => Tower.reflects_step _ k (hg t k), ?_⟩
    intro e x
    have h := gauge_arrow (testFamily θ A) g (.inl e) (centralEquiv R true x)
    have ht (t : Bool) (v : Fibre R t) :
        unitLinear (g (.inl t)) (centralEquiv R t v) = centralEquiv R t (onCentre g t v) :=
      ((centralEquiv R t).apply_symm_apply _).symm
    apply (centralEquiv R false).injective
    have hh : unitLinear (g (.inl false)) ((starRep (testFamily θ A)).arrow (.inl e)
          (centralEquiv R true x)) =
        (starRep M).arrow (.inl e) (unitLinear (g (.inl true)) (centralEquiv R true x)) :=
      h.symm
    refine Eq.trans (ht false (arrowMap A e x)).symm ?_
    refine Eq.trans (congrArg (unitLinear (g (.inl false))) (test_central θ A e x).symm) ?_
    refine Eq.trans hh ?_
    exact Eq.trans (congrArg ((starRep M).arrow (.inl e)) (ht true x))
      (extract_arrow M e (onCentre g true x))

end BLMMRPrimitive.Flags
end
