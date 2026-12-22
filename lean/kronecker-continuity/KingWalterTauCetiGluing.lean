import KingWalterRelativePoint
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section

/-! Connect TauCeti's compact-manifold gluing theorem to the point-index
functional of the experiment. The only geometric input here is a parallel
family of local homology classes nonzero at the marked point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem pointIndex_unit_of_parallel {X E : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
    {a : X} {r : ℕ} (hr : finrank ℝ E = r) {δ : TotalDual (TopCat.of X)}
    (h : pointIndex (TopCat.of X) a r δ)
    (α : ∀ x : X, (TauCeti.localHomology rationalCoefficients {x} r : ModuleCat ℚ))
    (hα : ∀ {x y : FundamentalGroupoid X} (f : x ⟶ y),
      TauCeti.localHomologyTransport rationalCoefficients X E r f (α x.as) = α y.as)
    (ha : α a ≠ 0) : ∃ z, δ r z = 1 := by
  obtain ⟨η,⟨v,hv⟩,he⟩ := pointIndex_relative h
  let e := TauCeti.localHomologySingletonLinearEquiv rationalCoefficients hr
    (LinearEquiv.refl ℚ ℚ) a
  let hv' : (TauCeti.localHomology rationalCoefficients {a} r : ModuleCat ℚ) :=
    v
  have hne : e (α a) ≠ 0 := by
    intro h0
    apply ha
    exact e.injective (h0.trans (map_zero e).symm)
  let t : ℚ := e hv' / e (α a)
  have ht : t • α a = hv' := by
    apply e.injective
    rw [map_smul]
    change (e hv' / e (α a)) * e (α a) = e hv'
    exact div_mul_cancel₀ _ hne
  obtain ⟨z,hz,_⟩ :=
    TauCeti.existsUnique_singularHomology_localHomologyRestriction_eq_of_invariant
      rationalCoefficients hr α hα
  have hπ : (relativePair (TopCat.of X) (omitPoint a)).homologyπ rationalCoefficients r z =
      α a := by
    exact (TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ
      rationalCoefficients a z).symm.trans (hz a)
  let π := ((relativePair (TopCat.of X) (omitPoint a)).homologyπ rationalCoefficients r).hom
  have hvz : π (t • z) = v :=
    (map_smul π t z).trans ((congrArg (fun u => t • u) hπ).trans ht)
  exact ⟨t • z,(he (t • z)).trans ((congrArg η hvz).trans hv)⟩

end KingWalterExperiment
