import KingWalterProjectedCore
import KingWalterMovingProjective
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! A continuous idempotent with the tautological line as image.
An auxiliary Hermitian metric is transported from Euclidean space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open Module

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

def rayMetric (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H] :
    H ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ H)) :=
  (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])).toContinuousLinearEquiv

def rayCoefficient (u : H) : H →ₗ[ℂ] ℂ where
  toFun v := inner ℂ (rayMetric H u) (rayMetric H v) / inner ℂ (rayMetric H u) (rayMetric H u)
  map_add' v w := by rw [map_add,inner_add_right,add_div]
  map_smul' c v := by
    change inner ℂ (rayMetric H u) (rayMetric H (c • v)) / inner ℂ (rayMetric H u) (rayMetric H u) =
      c * (inner ℂ (rayMetric H u) (rayMetric H v) / inner ℂ (rayMetric H u) (rayMetric H u))
    rw [map_smul,inner_smul_right,mul_div_assoc]

theorem rayCoefficient_self {u : H} (hu : u ≠ 0) : rayCoefficient u u = 1 := by
  have hn : rayMetric H u ≠ 0 := frame_vector_ne (rayMetric H) hu
  exact div_self (inner_self_ne_zero.mpr hn)

def rayMap (u : H) : H →ₗ[ℂ] H where
  toFun v := rayCoefficient u v • u
  map_add' v w := by rw [map_add,add_smul]
  map_smul' c v := by
    change rayCoefficient u (c • v) • u = c • rayCoefficient u v • u
    rw [map_smul,smul_eq_mul,mul_smul]

theorem rayMap_smul (u : H) {c : ℂ} (hc : c ≠ 0) : rayMap (c • u) = rayMap u := by
  apply LinearMap.ext
  intro v
  change rayCoefficient (c • u) v • c • u = rayCoefficient u v • u
  rw [smul_smul]
  have he : rayCoefficient (c • u) v * c = rayCoefficient u v := by
    change (inner ℂ (rayMetric H (c • u)) (rayMetric H v) /
      inner ℂ (rayMetric H (c • u)) (rayMetric H (c • u))) * c =
      inner ℂ (rayMetric H u) (rayMetric H v) / inner ℂ (rayMetric H u) (rayMetric H u)
    have hn : starRingEnd ℂ c ≠ 0 := star_ne_zero.mpr hc
    rw [map_smul,inner_smul_left,inner_smul_left,inner_smul_right,
      mul_div_mul_left _ _ hn,mul_comm c (inner ℂ _ _),div_mul_eq_div_div,div_mul_cancel₀ _ hc]
  rw [he]

def rayProjection (L : Projectivization ℂ H) : H →ₗ[ℂ] H :=
  Projectivization.lift (fun u => rayMap u.val) (by
    intro a b c h
    have hc : c ≠ 0 := by
      intro he
      exact a.property (h.trans (by rw [he,zero_smul]))
    exact (congrArg rayMap h).trans (rayMap_smul _ hc)) L

theorem rayProjection_mk (u : H) (hu : u ≠ 0) :
    rayProjection (Projectivization.mk ℂ u hu) = rayMap u := rfl

theorem rayProjection_apply (L : Projectivization ℂ H) (v : H) :
    rayProjection L v = rayCoefficient L.rep v • L.rep := by
  have h := rayProjection_mk L.rep L.rep_ne_zero
  rw [L.mk_rep] at h
  rw [h]
  rfl

theorem rayProjection_rep (L : Projectivization ℂ H) : rayProjection L L.rep = L.rep := by
  rw [rayProjection_apply,rayCoefficient_self L.rep_ne_zero,one_smul]

theorem rayProjection_family : projectionFamily (rayProjection (H := H)) := by
  constructor
  · have hc : Continuous (fun L : Projectivization ℂ H => (rayProjection L).toContinuousLinearMap) := by
      rw [continuous_clm_apply]
      intro v
      apply Projectivization.continuous_iff.mpr
      let W := {u : H // u ≠ 0}
      have hg : Continuous (fun u : W => rayMetric H u.val) :=
        (rayMetric H).continuous.comp continuous_subtypeVal
      have hn (u : W) : inner ℂ (rayMetric H u.val) (rayMetric H u.val) ≠ 0 :=
        inner_self_ne_zero.mpr (frame_vector_ne (rayMetric H) u.property)
      exact ((hg.inner (continuous_const (y := rayMetric H v))).div (hg.inner hg) hn).smul
        continuous_subtypeVal
    exact (hc.comp continuous_fst).clm_apply continuous_snd
  · intro L v
    rw [rayProjection_apply L v,map_smul,rayProjection_rep]

end KingWalterExperiment
