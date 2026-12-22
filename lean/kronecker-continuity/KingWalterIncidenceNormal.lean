import KingWalterNormalChart
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Ring.Commute

/-! The real Jacobian in the affine line chart of the stabilized section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open KroneckerScopedModuli

variable (E K : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The first point is fixed. The remaining coordinates are the orbit and
complement components of a vector normalized to have scalar coordinate one. -/
def incidenceNormal : (E × K) →L[ℝ] E × K :=
  (-ContinuousLinearMap.fst ℝ E K).prod (ContinuousLinearMap.snd ℝ E K)

theorem incidenceNormal_apply (p : E × K) : incidenceNormal E K p = (-p.1,p.2) := rfl

theorem incidenceNormal_involutive : Function.Involutive (incidenceNormal E K) := by
  intro p
  rw [incidenceNormal_apply, incidenceNormal_apply]
  simp

theorem incidenceNormal_det : LinearMap.det (incidenceNormal E K).toLinearMap = 1 := by
  let A := (incidenceNormal E K).toLinearMap
  let J := ((Complex.I • ContinuousLinearMap.fst ℝ E K).prod
    (ContinuousLinearMap.snd ℝ E K)).toLinearMap
  have hJ : J.comp J = A := by
    apply LinearMap.ext
    intro p
    change (Complex.I • Complex.I • p.1,p.2) = (-p.1,p.2)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hA : A.comp A = LinearMap.id :=
    LinearMap.ext (incidenceNormal_involutive E K)
  have hn : 0 ≤ LinearMap.det A := by
    rw [← hJ, LinearMap.det_comp]
    exact mul_self_nonneg _
  have he := congrArg LinearMap.det hA
  rw [LinearMap.det_comp, LinearMap.det_id] at he
  exact (mul_self_eq_one_iff.mp he).resolve_right (ne_of_gt (lt_of_lt_of_le
    (neg_lt_zero.mpr zero_lt_one) hn))

theorem incidenceNormal_regular (p : E × K) :
    HasFDerivAt (incidenceNormal E K) (incidenceNormal E K) p ∧
    LinearMap.det (fderiv ℝ (incidenceNormal E K) p).toLinearMap = 1 := by
  have hd : HasFDerivAt (incidenceNormal E K) (incidenceNormal E K) p :=
    (incidenceNormal E K).hasFDerivAt
  exact ⟨hd, by rw [hd.fderiv, incidenceNormal_det]⟩

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
  (T : Type) [NormedAddCommGroup T] [NormedSpace ℂ T]

include hz in
/-- In simultaneous source and target frames on an actual quotient neighbourhood,
the entire stabilized affine section is the indicated real-linear map.
The extra component is carried by the identity. -/
theorem incidence_normal_chart (hF : IsSplitting D M F) :
    ∃ (O : Set Y) (B : Set (SliceSpace D M.val F)), IsOpen O ∧
      ∃ h : P.project M ∈ O, IsOpen B ∧ 0 ∈ B ∧
      ∃ (a : O ≃ₜ B) (s : O → Representatives D), Continuous s ∧
        (∀ y : O, P.project (s y) = y.val) ∧
        (∀ y : O, (a y).val = 0 ↔ y.val = P.project M) ∧
        ∀ y : O, IsUnit (straightener D M F (0,(a y).val.val)) ∧
          ∀ (k : OrbitSpace D M) (t : T),
            let q := incidenceNormal (SliceSpace D M.val F) (OrbitSpace D M × T)
              ((a y).val,k,t)
            (pairedComplex D (repCoords D (s ⟨P.project M,h⟩), repCoords D (s y))
              (sumSource D M F (1,k)),t) =
            (straightener D M F (0,(a y).val.val)
              (sumTarget D M F (q.1,q.2.1)),q.2.2) := by
  obtain ⟨O,B,ho,hm,hb,hz0,_,a,s,hs,hp,he,hn⟩ := normal_chart D hz P M F hF
  refine ⟨O,B,ho,hm,hb,hz0,a,s,hs,hp,he,?_⟩
  intro y
  have hx := (he ⟨P.project M,hm⟩).mpr rfl
  obtain ⟨hu,heq⟩ := hn ⟨P.project M,hm⟩ y
  rw [hx] at hu heq
  refine ⟨hu, fun k t => ?_⟩
  have h := heq 1 k
  rw [zero_sub, one_smul] at h
  exact Prod.ext h rfl

end KingWalterExperiment
