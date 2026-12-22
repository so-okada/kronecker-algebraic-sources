import KingWalterMixedTotal
import KingWalterComplex
import KingWalterDiagonalExtension

/-! The ordinary Euler problem uses the canonical quotient. This result
constructs one first-factor map for both bundles in its diagonal complex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum
open scoped Topology Matrix
variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

open CategoryTheory KroneckerApplicationScope KroneckerOrdinarySingularEuler

def hasFiberComparison {S T E : Type} [TopologicalSpace S] [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {ι κ : Type}
    (q : S → T) (A : VectorBundleCore ℂ S E ι) (B : VectorBundleCore ℂ T E κ) : Prop :=
  ∃ L : ∀ x, A.Fiber x →ₗ[ℂ] B.Fiber (q x), (∀ x, Function.Bijective (L x)) ∧
    Continuous (fun u : A.TotalSpace => (⟨q u.1,L u.1 u.2⟩ : B.TotalSpace))

theorem mixed_model [T2Space Y] (ha : Acyclic D) (hb : Balanced D) (hi : Indivisible D)
    {α : D.V → ℤ} (hα : degree D α = 1) (h0 : Nonzero D) :
    ∃ n : ℕ, ∃ j : Y ⟶ vertexBase D n, evenDual (vertexBase D n) = ⊤ ∧
      hasFiberComparison (mixedMap j) (vertexHomBundle D h0 P hα)
        (mixedBundle D h0 P hα n id id) ∧
      hasFiberComparison (mixedMap j) (arrowHomBundle D h0 P hα)
        (mixedBundle D h0 P hα n D.source D.target) := by
  let : CompactSpace Y := presentation_compact D ha hb hi P
  obtain ⟨n,c,f,hf⟩ := finite_frames D h0 P
  exact ⟨n,firstClassifier D h0 P hα c f hf,vertexBase_even D n,
    ⟨mixedFiberMap D h0 P hα c f hf id id,mixedFiberMap_bijective D h0 P hα c f hf id id,
      mixedTotalMap_continuous D h0 P hα c f hf id id⟩,
    ⟨mixedFiberMap D h0 P hα c f hf D.source D.target,
      mixedFiberMap_bijective D h0 P hα c f hf D.source D.target,
      mixedTotalMap_continuous D h0 P hα c f hf D.source D.target⟩⟩

theorem canonical_mixed_model (ha : Acyclic D) (hb : Balanced D) (hi : Indivisible D)
    (h0 : Nonzero D) :
    let Q := KroneckerScopedCanonicalGeometry.canonicalPresentation D
    ∃ α : D.V → ℤ, ∃ hα : degree D α = 1, ∃ n : ℕ, ∃ j : canonical D ⟶ vertexBase D n,
      evenDual (vertexBase D n) = ⊤ ∧
      hasFiberComparison (mixedMap j) (vertexHomBundle D h0 Q hα)
        (mixedBundle D h0 Q hα n id id) ∧
      hasFiberComparison (mixedMap j) (arrowHomBundle D h0 Q hα)
        (mixedBundle D h0 Q hα n D.source D.target) := by
  let : T2Space (canonical D) :=
    KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
  obtain ⟨α,hα⟩ := degree_one D h0 hb hi
  exact ⟨α,hα,mixed_model D (KroneckerScopedCanonicalGeometry.canonicalPresentation D)
    ha hb hi hα h0⟩

end KingWalterExperiment
