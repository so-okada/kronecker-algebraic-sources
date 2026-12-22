import KingWalterBundleIncidence
import KingWalterColumnPatch

/-! The real degree of the suspended class agrees with the local
dimension of the quotient times the projective parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology
open Module

theorem incidence_real_rank (D : Datum) (hz : Nonzero D) (M : Representatives D)
    (F : ArrowCoords D →L[ℂ] VertexSpace D) (hF : IsSplitting D M F)
    {Z H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {R : Z → H →ₗ[ℂ] H} (hr : uniformImage (VertexSpace D) R) (z : Z) :
    finrank ℝ (StableModel (VertexSpace D) (ArrowCoords D) H) =
      2 * (modelDimension D + (finrank ℂ H - 1)) := by
  obtain ⟨j,r,hl,_⟩ := hr z
  let b := splitCoordinates j r hl
  have he := b.finrank_eq
  have ht := stabilized_target_rank D hz M F b hF
  rw [finrank_prod] at he ht
  unfold StableModel
  rw [finrank_real_of_complex,finrank_prod,finrank_fin_fun]
  omega

end KingWalterExperiment
