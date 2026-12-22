import KingWalterIncidenceRelativeGraph
import KingWalterGraphOrientation
import KingWalterProjectivePaths
import KingWalterIncidenceConnected
import KingWalterTauCetiGluing

/-! We prove the Euler consequence of King–Walter, Theorem 3(c), used
in Theorem 1.1 and Lemma 7.80. The relative polar graph orients the
incidence fiber. Connectedness of the product of Grassmannians lets
one normalized cycle suffice for the projection formula. See ../KING-WALTER.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace KingWalterExperiment
open CategoryTheory Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open KroneckerScopedModuli KroneckerStableOrbitEuler KroneckerAllMPublishedDatum
open KroneckerApplicationScope KroneckerRingQuiverFamilies

theorem incidence_graph_cycle (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D) (n : ℕ)
    (u : C(canonical D,Projectivization ℂ (Fin n → VertexSpace D))) (x : canonical D)
    (δ : TotalDual (TopCat.of (IncidenceFiber D n))) :
    let r := 2 * (modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1))
    pointIndex _ (x,u x) r δ →
    ∀ ψ : Dual ℚ (TauCeti.localHomology rationalCoefficients
        (movingGraph (incidenceGraphPoint u)) r : ModuleCat ℚ),
      (∀ y : canonical D, ∃ v : (TauCeti.localHomology rationalCoefficients
        ({(y,u y)} : Set (IncidenceFiber D n)) r : ModuleCat ℚ),
        ψ (graphLocalAt (incidenceGraphPoint u) y r v) = 1) →
      ∃ z, δ r z = 1 := by
  intro r h ψ hψ
  let : ChartedSpace (IncidenceModel D n) (IncidenceFiber D n) := incidenceChartedSpace D hz n
  let : T2Space (canonical D) :=
    KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
  let : T2Space (Projectivization ℂ (Fin n → VertexSpace D)) := projective_separated _
  let : CompactSpace (canonical D) := canonical_compact D ha hb hi
  let : CompactSpace (Projectivization ℂ (Fin n → VertexSpace D)) := projective_compact _
  let : SimplyConnectedSpace (Projectivization ℂ (Fin n → VertexSpace D)) :=
    projective_simplyConnected (u x)
  have hr : finrank ℝ (IncidenceModel D n) = r := incidenceModel_real_rank D n
  obtain ⟨β,hβ,hpar⟩ := parallel_from_graph u r hr ψ hψ
  exact pointIndex_unit_of_parallel (X := IncidenceFiber D n) (a := (x,u x))
    hr h β hpar (hβ x)

/-- Positivity for the ordinary Euler characteristic of every nonempty
covered acyclic stable moduli space with balanced weight and dimension
vector indivisible for that weight. -/
theorem king_walter_positive (G : Geometry) :
    ∀ (D : Datum) [Covered D], Acyclic D → Nonzero D → Balanced D →
      Indivisible D → Nonempty (G.space D) → 1 ≤ G.euler D := by
  intro D _ ha hz hb hi hne
  by_cases hd : 0 < modelDimension D
  · have hneY : Nonempty (canonical D) := hne.map (G.comparison D).symm
    let x := Classical.choice hneY
    obtain ⟨b,g,hB,n,u,w,hw,hc,hpoints,ψ,hψ⟩ :=
      incidence_relative_graph D ha hz hb hi hd hneY
    let Y := canonical D
    let T := Projectivization ℂ (Fin n → VertexSpace D)
    let r := 2 * (modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1))
    let : PathConnectedSpace (vertexBase D b) := vertexBase_pathConnected D b ⟨g x⟩
    obtain ⟨z,hz'⟩ := incidence_graph_cycle D ha hz hb hi n u x _ (hpoints x) ψ hψ
    have hf (y : Y) :
        pullDual (sliceInclusion Y T y) (pullDual (incidenceClassifier g T) w) r z = 1 := by
      rw [incidence_slice_constant g T w y x]
      exact hz'
    have hr : Even r := ⟨modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1),
      by dsimp [r]; omega⟩
    exact positive_of_odd_vanishing G D hne
      (incidence_odd_vanishing g T r hr (canonical_finite D) hB w hw z hf hc)
  · have hr : (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) <
        ∑ v, D.dimension v * D.dimension v := by
      unfold modelDimension at hd
      omega
    rw [rigid_euler_one G D hne hr]

end KingWalterExperiment
