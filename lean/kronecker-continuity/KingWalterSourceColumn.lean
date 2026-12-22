import KingWalterMovingColumn

/-! Affine coordinates for the stabilized commutation equations in
a moving source frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace KingWalterExperiment
open KroneckerScopedModuli Topology

variable {X H : Type} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]
variable (D : Datum) (hz : Nonzero D) (M : Representatives D)
  (F : ArrowCoords D →L[ℂ] VertexSpace D)
  {Y : TopCat.{0}} (P : Presentation D Y) {α : D.V → ℤ} (hα : degree D α = 1)
  {Z T : Type} [TopologicalSpace Z] [NormedAddCommGroup T] [NormedSpace ℂ T]
  [FiniteDimensional ℂ T]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}

/-- The normalized vectors are the affine coordinates of the *same*
stabilization used in the global section. -/
theorem moving_column_patch (hF : IsSplitting D M F)
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r) (p : X → Y × Y)
    (a : X → VertexSpace D ≃ₗ[ℂ] VertexSpace D)
    (ha' : ∀ v, Continuous fun x => (⟨p x,a x v⟩ : (vertexHomBundle D hz P hα).TotalSpace))
    (l : X → T →ₗ[ℂ] H) (hl : ∀ x, nullFrame (R (q (p x))) (l x))
    (hl' : ∀ t, Continuous fun x => l x t) :
    ∃ u : X × OrbitSpace D M × T → H, Continuous u ∧ ∃ hu : ∀ z, u z ≠ 0,
      IsOpenEmbedding (fun z => (z.1,Projectivization.mk ℂ (u z) (hu z))) ∧
      ∀ z, u z = j (p z.1) (a z.1 (sumSource D M F (1,z.2.1))) + l z.1 z.2.2 := by
  let L (x : X) := ((j (p x)).comp (a x).toLinearMap).coprod (l x)
  have hL (x : X) : Function.Bijective (L x) := realized_split ha (p x) (a x) (l x) (hl x)
  have hc (v : VertexSpace D × T) : Continuous (fun x => L x v) :=
    (ha.2.1.comp (ha' v.1)).add (hl' v.2)
  exact split_affine_patch L hL hc (sumSource D M F) (sumSource_bijective D M F hz hF)

end KingWalterExperiment
