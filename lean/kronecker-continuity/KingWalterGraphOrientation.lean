import KingWalterGraphParallel
import KingWalterProductPaths

/-! Extend a normalized local class on a graph by transport along
vertical paths. The first projection detects path classes, so transport
along an arbitrary path agrees with the extension at its endpoint. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory Module
open DifferentialGeometry.Homology KroneckerOrdinarySingularEuler KingDimcaExperiment

variable {Y X T E : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem parallel_on_graph [T2Space X] [ChartedSpace E X] (u : C(Y,X))
    (r : ℕ) (hr : finrank ℝ E = r)
    (η : Dual ℚ (TauCeti.localHomology rationalCoefficients (movingGraph u) r : ModuleCat ℚ))
    (hη : ∀ y : Y, ∃ z : (TauCeti.localHomology rationalCoefficients {u y} r : ModuleCat ℚ),
      η (graphLocalAt u y r z) = 1) :
    ∃ α : ∀ y : Y, (TauCeti.localHomology rationalCoefficients {u y} r : ModuleCat ℚ),
      (∀ y, α y ≠ 0) ∧
      ∀ {x y : FundamentalGroupoid Y} (f : x ⟶ y),
        TauCeti.localHomologyTransport rationalCoefficients X E r
          ((FundamentalGroupoid.map u).map f) (α x.as) = α y.as := by
  choose α hα using hη
  refine ⟨α,?_,?_⟩
  · intro x hx
    have h := hα x
    rw [hx,map_zero,map_zero] at h
    exact zero_ne_one h
  · intro x y f
    let e := TauCeti.localHomologySingletonLinearEquiv rationalCoefficients hr
      (LinearEquiv.refl ℚ ℚ) (u y.as)
    refine local_unit_unique e (η.comp (graphLocalAt u y.as r).hom) ?_ (hα y.as)
    have h := graph_local_transport_all (E := E) u r f
    exact (congrArg η (ConcreteCategory.congr_hom h (α x.as))).trans (hα x.as)

theorem parallel_from_graph [SimplyConnectedSpace T] [T2Space (Y × T)]
    [ChartedSpace E (Y × T)] (u : C(Y,T)) (r : ℕ) (hr : finrank ℝ E = r)
    (η : Dual ℚ (TauCeti.localHomology rationalCoefficients
      (movingGraph (incidenceGraphPoint u)) r : ModuleCat ℚ))
    (hη : ∀ y : Y, ∃ z : (TauCeti.localHomology rationalCoefficients
      {incidenceGraphPoint u y} r : ModuleCat ℚ),
      η (graphLocalAt (incidenceGraphPoint u) y r z) = 1) :
    ∃ β : ∀ x : Y × T, (TauCeti.localHomology rationalCoefficients {x} r : ModuleCat ℚ),
      (∀ y : Y, β (incidenceGraphPoint u y) ≠ 0) ∧
      ∀ {x y : FundamentalGroupoid (Y × T)} (f : x ⟶ y),
        TauCeti.localHomologyTransport rationalCoefficients (Y × T) E r f
          (β x.as) = β y.as := by
  obtain ⟨α,hne,ha⟩ := parallel_on_graph (incidenceGraphPoint u) r hr η hη
  let β := fun x : Y × T => TauCeti.localHomologyTransport rationalCoefficients
    (Y × T) E r (graphVertical u x) (α x.1)
  refine ⟨β,?_,?_⟩
  · intro y
    dsimp only [β]
    erw [graphVertical_graph,TauCeti.localHomologyTransport_id]
    exact hne y
  · intro x y f
    let p := (FundamentalGroupoid.map (ContinuousMap.fst : C(Y × T,Y))).map f
    have h := congrArg (fun g => TauCeti.localHomologyTransport rationalCoefficients
      (Y × T) E r g) (graphVertical_naturality u f)
    erw [TauCeti.localHomologyTransport_comp,TauCeti.localHomologyTransport_comp] at h
    exact (ConcreteCategory.congr_hom h (α x.as.1)).trans
      (congrArg (fun v => TauCeti.localHomologyTransport rationalCoefficients
        (Y × T) E r (graphVertical u y.as) v) (ha p))

end KingWalterExperiment
