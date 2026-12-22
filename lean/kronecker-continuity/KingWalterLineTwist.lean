import KingWalterRayProjection

/-! Realize the tensor product with the dual tautological line as the image of
an idempotent on a fixed space of operators. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable {Z H K : Type} [TopologicalSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

def lineTwist (P : Z → K →ₗ[ℂ] K) (p : Z × Projectivization ℂ H) :
    (H →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] K) where
  toFun A := ((P p.1).comp (A.toLinearMap.comp (rayProjection p.2))).toContinuousLinearMap
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_add (P p.1) (A (rayProjection p.2 v)) (B (rayProjection p.2 v))
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_smul (P p.1) c (A (rayProjection p.2 v))

omit [TopologicalSpace Z] in
theorem lineTwist_apply (P : Z → K →ₗ[ℂ] K) (p : Z × Projectivization ℂ H)
    (A : H →L[ℂ] K) (v : H) : lineTwist P p A v = P p.1 (A (rayProjection p.2 v)) := rfl

theorem lineTwist_family (P : Z → K →ₗ[ℂ] K) (hp : projectionFamily P) :
    projectionFamily (lineTwist (H := H) P) := by
  constructor
  · rw [continuous_clm_apply]
    intro v
    have h : Continuous fun p : (Z × Projectivization ℂ H) × (H →L[ℂ] K) =>
        rayProjection p.1.2 v :=
      rayProjection_family.1.comp (continuous_fst.snd.prodMk continuous_const)
    exact hp.1.comp (continuous_fst.fst.prodMk (continuous_snd.clm_apply h))
  · intro p A
    apply ContinuousLinearMap.ext
    intro v
    rw [lineTwist_apply,lineTwist_apply,rayProjection_family.2,hp.2]
    rfl

omit [TopologicalSpace Z] in
theorem lineTwist_fixed_iff (P : Z → K →ₗ[ℂ] K) (p : Z × Projectivization ℂ H)
    (A : H →L[ℂ] K) :
    lineTwist P p A = A ↔ (P p.1 (A p.2.rep) = A p.2.rep ∧
      ∀ v, A v = rayCoefficient p.2.rep v • A p.2.rep) := by
  constructor
  · intro h
    have he (v : H) : P p.1 (A (rayProjection p.2 v)) = A v :=
      congrArg (fun B : H →L[ℂ] K => B v) h
    have hr := he p.2.rep
    rw [rayProjection_rep] at hr
    refine ⟨hr,fun v => ?_⟩
    calc
      A v = P p.1 (A (rayProjection p.2 v)) := (he v).symm
      _ = _ := by rw [rayProjection_apply,map_smul,map_smul,hr]
  · rintro ⟨hr,hv⟩
    apply ContinuousLinearMap.ext
    intro v
    rw [lineTwist_apply,rayProjection_apply,map_smul,map_smul,hr]
    exact (hv v).symm

/-- Restriction to the tautological line, represented on the common ambient space. -/
def lineRestriction (A : H →ₗ[ℂ] K) (L : Projectivization ℂ H) : H →L[ℂ] K :=
  (A.comp (rayProjection L)).toContinuousLinearMap

theorem lineRestriction_continuous (A : Z → H →ₗ[ℂ] K)
    (ha : Continuous fun p : Z × H => A p.1 p.2) :
    Continuous fun p : Z × Projectivization ℂ H => lineRestriction (A p.1) p.2 := by
  rw [continuous_clm_apply]
  intro v
  have h : Continuous fun p : Z × Projectivization ℂ H => rayProjection p.2 v :=
    rayProjection_family.1.comp (continuous_snd.prodMk continuous_const)
  exact ha.comp (continuous_fst.prodMk h)

theorem lineRestriction_zero_iff (A : H →ₗ[ℂ] K) (L : Projectivization ℂ H) :
    lineRestriction A L = 0 ↔ A L.rep = 0 := by
  constructor
  · intro h
    have he : A (rayProjection L L.rep) = 0 := congrArg (fun B : H →L[ℂ] K => B L.rep) h
    rwa [rayProjection_rep] at he
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    change A (rayProjection L v) = 0
    rw [rayProjection_apply,map_smul,h,smul_zero]

omit [TopologicalSpace Z] in
theorem lineRestriction_fixed (P : Z → K →ₗ[ℂ] K) (z : Z) (A : H →ₗ[ℂ] K)
    (ha : ∀ u, P z (A u) = A u) (L : Projectivization ℂ H) :
    lineTwist P (z,L) (lineRestriction A L) = lineRestriction A L := by
  apply ContinuousLinearMap.ext
  intro v
  change P z (A (rayProjection L (rayProjection L v))) = A (rayProjection L v)
  rw [rayProjection_family.2,ha]

end KingWalterExperiment
