import KingWalterTargetColumn
import KingWalterSourceColumn

/-! Evaluate the continuous twisted section in moving coordinates on the
base and the projective fibers. This also identifies the entire target
space in those coordinates, including away from the zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)
  (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
  {X Z H K T : Type} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}
  {k : Y × Y → ArrowCoords D →ₗ[ℂ] K} {s : Y × Y → K →ₗ[ℂ] ArrowCoords D}

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ T]

theorem projected_patch (hF : IsSplitting D M F)
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s)
    (p : X → Y × Y) (hp : Continuous p) (i : Y × Y) (hi : ∀ x, p x ∈ pairDomain D hz P i)
    (L N : X → Representatives D) (hL : Continuous L) (hN : Continuous N)
    (h₁ : ∀ x, P.project (L x) = (p x).1) (h₂ : ∀ x, P.project (N x) = (p x).2)
    (l : X → T →ₗ[ℂ] H) (hl : ∀ x, nullFrame (R (q (p x))) (l x))
    (hl' : ∀ t, Continuous fun x => l x t)
    (G : X → ArrowCoords D →L[ℂ] ArrowCoords D) (hg : Continuous G) (hu : ∀ x, IsUnit (G x))
    (y : X → SliceSpace D M.val F)
    (he : ∀ x w, pairedComplex D (repCoords D (L x),repCoords D (N x))
      (sumSource D M F (1,w)) = G x (sumTarget D M F (-y x,w))) :
    ∃ ψ : X × OrbitSpace D M × T → Projectivization ℂ H,
      Topology.IsOpenEmbedding (fun z => (z.1,ψ z)) ∧
      ∃ τ : X × OrbitSpace D M × T → ColumnModel D M F T →ₗ[ℂ] (H →L[ℂ] K × H),
        (∀ v, Continuous fun z => τ z v) ∧
        (∀ z, fixedFrame (lineTwist (sumProjection R S) (q (p z.1),ψ z)) (τ z)) ∧
        ∀ z, incidenceSection D hz P j r k (p z.1,ψ z) =
          τ z (incidenceNormal (SliceSpace D M.val F) (OrbitSpace D M × T) (y z.1,z.2)) := by
  obtain ⟨a,b,hv,hw,hd⟩ := representative_frames D hz P hα p hp i hi L N hL hN h₁ h₂
  obtain ⟨u,hc,hn,ho,heq⟩ := moving_column_patch D hz M F P hα hF ha p a hv l hl hl'
  let B := fun x => targetColumn D M F (k (p x)) (b x) (G x) (l x)
  have hB (v) : Continuous (fun x => B x v) :=
    targetColumn_continuous D hz P hα M F hb p b hw G hg l hl' v
  let ψ := fun z => Projectivization.mk ℂ (u z) (hn z)
  refine ⟨ψ,ho,fun z => twistedFrame (u z) (B z.1),?_,?_,?_⟩
  · exact twistedFrame_continuous u hc hn (fun z => B z.1)
      (fun v => (hB v).comp continuous_fst)
  · intro z
    exact twistedFrame_fixed (targetColumn_fixed D hz P hα M F hF hb (p z.1)
      (b z.1) (G z.1) (hu z.1) (l z.1) (hl z.1)) (hn z)
  · intro z
    apply lineRestriction_in_frame (hn z)
    have h0 := ((hl z.1).2 _).mpr ⟨z.2.2,rfl⟩
    rw [heq z,ambient_column_eval D hz P hα ha k _ _ _ h0,hd,he]
    rfl

end KingWalterExperiment
