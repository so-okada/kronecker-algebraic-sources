import KingWalterDiagonalRestriction

/-! The Whitney product formula with the rank bound suffices to give
support on the diagonal. The characteristic series is an explicit input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

open KroneckerScopedModuli

def whitneyForInjections (c : BundleSeries) (p : DualMultiplication) : Prop :=
  ∀ {X Z : TopCat.{0}} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι κ : Type} (A : VectorBundleCore ℂ X E ι) (B : VectorBundleCore ℂ X F κ)
    (L : ∀ x, A.Fiber x →ₗ[ℂ] B.Fiber x),
    Continuous (fun u : A.TotalSpace => (⟨u.1,L u.1 u.2⟩ : B.TotalSpace)) →
    ∀ j : Z ⟶ X, (∀ z, Function.Injective (L (j z))) →
    (∀ a, p Z a (pullDual j (c X A 0)) = a) ∧
    ∃ w : ℕ → TotalDual Z,
      (∀ n, (∑ i : Fin (n+1), p Z (w i.val) (pullDual j (c X A (n-i.val)))) =
        pullDual j (c X B n)) ∧
      ∀ k, (∀ z : Z, finrank ℂ (B.Fiber (j z) ⧸ LinearMap.range (L (j z))) < k) → w k = 0

theorem diagonal_support_of_whitney (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}}
    (P : Presentation D Y) {α : D.V → ℤ} (hα : degree D α = 1)
    (c : BundleSeries) (p : DualMultiplication) (hp : naturalProduct p)
    (hw : whitneyForInjections c p) :
    pullDual (inclusionQ _ (regularPairs Y))
      (complexCoefficient D hz P hα c p (modelDimension D)) = 0 := by
  let j := inclusionQ (squareSpace Y) (regularPairs Y)
  obtain ⟨hu,w,he,hr⟩ := hw (X := squareSpace Y) (vertexHomBundle D hz P hα)
    (arrowHomBundle D hz P hα) (differential D hz P hα)
    (totalDifferential_continuous D hz P hα) j (differential_injective_off D hz P hα)
  exact virtual_restriction_zero j p hp (c (squareSpace Y) (vertexHomBundle D hz P hα))
    (c (squareSpace Y) (arrowHomBundle D hz P hα)) (modelDimension D) hu w he
    (hr _ (differential_rank_off D hz P hα))

end KingWalterExperiment
