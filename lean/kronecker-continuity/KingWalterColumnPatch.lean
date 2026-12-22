import KingWalterIncidenceNormal
import KingWalterProjectiveIncidence

/-! The normalized column really parametrizes an open affine patch in the
projectivized stabilized source. Compute the dimension in these coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open KroneckerScopedModuli Module

variable (D : Datum) (hz : Nonzero D) (M : Representatives D)
  (F : ArrowCoords D →L[ℂ] VertexSpace D)
  {H T : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  (b : H ≃ₗ[ℂ] VertexSpace D × T)

def columnFrame (hF : IsSplitting D M F) :
    H ≃L[ℂ] ℂ × OrbitSpace D M × T :=
  let J := LinearEquiv.ofBijective _ (sumSource_bijective D M F hz hF)
  let L := (LinearEquiv.prodAssoc ℂ ℂ (OrbitSpace D M) T).symm
  ((L.trans ((J.prodCongr (LinearEquiv.refl ℂ T)).trans b.symm)).toContinuousLinearEquiv).symm

theorem columnFrame_apply (hF : IsSplitting D M F) (k : OrbitSpace D M) (t : T) :
    b ((columnFrame D hz M F b hF).symm (1,k,t)) = (sumSource D M F (1,k),t) :=
  b.apply_symm_apply (sumSource D M F (1,k),t)

theorem columnFrame_patch (hF : IsSplitting D M F) :
    Topology.IsOpenEmbedding (affineLine (columnFrame D hz M F b hF)) ∧
    (columnFrame D hz M F b hF).symm (1,0,0) = b.symm (vertexIdentity D,0) := by
  refine ⟨affineLine_openEmbedding _,b.injective ?_⟩
  rw [columnFrame_apply,b.apply_symm_apply]
  have he : sumSource D M F (1,0) = vertexIdentity D := by
    change (1 : ℂ) • vertexIdentity D + F 0 = vertexIdentity D
    rw [one_smul,map_zero,add_zero]
  rw [he]

include hz b in
theorem stabilized_target_rank (hF : IsSplitting D M F) :
    finrank ℂ (ArrowCoords D × T) = modelDimension D + (finrank ℂ H - 1) := by
  have hs := (columnFrame D hz M F b hF).toLinearEquiv.finrank_eq
  have ht := (LinearEquiv.ofBijective _ (sumTarget_bijective D M F hF)).finrank_eq
  rw [finrank_prod,finrank_self,finrank_prod] at hs
  rw [finrank_prod,slice_dimension_eq D M F hF hz] at ht
  rw [finrank_prod]
  omega

end KingWalterExperiment
