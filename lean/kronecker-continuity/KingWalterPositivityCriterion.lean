import KingWalterWhitneySupport
import KingWalterDiagonalSupport

/-! Reduction of the positive Euler inequality to the missing operations
and normalization. All cohomological input is explicit in the statement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

open KroneckerScopedModuli KroneckerApplicationScope

theorem positive_of_operations (G : Geometry) (D : Datum) [Covered D]
    (ha : Acyclic D) (hz : Nonzero D) (hb : Balanced D) (hi : Indivisible D)
    (hn : Nonempty (G.space D)) (c : BundleSeries) (hc : naturalSeries c)
    (p : DualMultiplication) (hp : naturalProduct p) (hw : whitneyForInjections c p)
    (hf : realizesFaces (squareSpace (canonical D)) (p (squareSpace (canonical D))))
    (push : TotalDual (squareSpace (canonical D)) →ₗ[ℚ] TotalDual (canonical D))
    (integrate : ∀ n, TotalDual (mixedSpace (vertexBase D n) (canonical D)) →ₗ[ℚ]
      TotalDual (vertexBase D n))
    (hbase : ∀ n (j : canonical D ⟶ vertexBase D n) z,
      pullDual j (integrate n z) = push (pullDual (mixedMap j) z))
    (hproj : ∀ z a, push (p (squareSpace (canonical D)) z (pullDual (firstMap (canonical D)) a)) =
      p (canonical D) (push z) a)
    {α : D.V → ℤ} (hα : degree D α = 1)
    (hnorm : ∀ a, p (canonical D) (push (complexCoefficient D hz
      (KroneckerScopedCanonicalGeometry.canonicalPresentation D) hα c p (modelDimension D))) a = a) :
    1 ≤ G.euler D := by
  let : T2Space (canonical D) :=
    KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
  let Q := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  have hs := diagonal_support_of_whitney D hz Q hα c p hp hw
  have hd := diagonal_multiplication D ha hz hb hi _ hf (complexCoefficient D hz Q hα c p (modelDimension D)) hs
  exact positive_of_odd_vanishing G D hn
    (odd_of_characteristic_series D hz Q hα ha hb hi (canonical_finite D)
      c hc p hp push integrate hbase hproj hd hnorm)

end KingWalterExperiment
