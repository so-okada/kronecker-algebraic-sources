import KingWalterRelativePoint
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section

/-! Relative moving-point maps. A path of parameters whose distinguished
points stay within a set induces a constant map out of its local homology.
This is a pair-level statement, stronger than equality of absolute slices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KroneckerOrdinarySingularEuler KingDimcaExperiment
open scoped unitInterval

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]

def movingGraph (u : C(Y,X)) : Set (Y × X) :=
  {p | p.2 = u p.1}

def graphSliceMap (y : Y) : C(X,Y × X) :=
  ⟨fun p => (y,p),continuous_const.prodMk continuous_id⟩

theorem graphSliceMap_preimage (u : C(Y,X)) (y : Y) :
    graphSliceMap y ⁻¹' movingGraph u = {u y} := by
  ext x
  rfl

theorem graphSliceMap_support (u : C(Y,X)) (y : Y) {K : Set X} (hy : u y ∈ K) :
    graphSliceMap y ⁻¹' movingGraph u ⊆ K := by
  rw [graphSliceMap_preimage]
  exact Set.singleton_subset_iff.mpr hy

theorem graph_slice_relative_homotopy (u : C(Y,X)) {y₀ y₁ : Y}
    (γ : Path y₀ y₁) (K : Set X) (hγ : ∀ t : I, u (γ t) ∈ K) (r : ℕ) :
    TauCeti.localHomologyMap rationalCoefficients (graphSliceMap y₀)
        (graphSliceMap_support u y₀ (γ.source ▸ hγ 0)) r =
      TauCeti.localHomologyMap rationalCoefficients (graphSliceMap y₁)
        (graphSliceMap_support u y₁ (γ.target ▸ hγ 1)) r := by
  let F : (graphSliceMap (X := X) y₀).Homotopy (graphSliceMap y₁) :=
    { toFun := fun p => (γ p.1,p.2)
      continuous_toFun := (γ.continuous.comp continuous_fst).prodMk continuous_snd
      map_zero_left := fun x => Prod.ext γ.source rfl
      map_one_left := fun x => Prod.ext γ.target rfl }
  apply TauCeti.localHomologyMap_eq_of_homotopy rationalCoefficients F
  intro t x hx h
  change x = u (γ t) at h
  exact hx (h.symm ▸ hγ t)

theorem graph_local_comparison (u : C(Y,X)) {y₀ y₁ : Y}
    (γ : Path y₀ y₁) (K : Set X) (hγ : ∀ t : I, u (γ t) ∈ K) (r : ℕ) :
    TauCeti.localHomologyRestriction rationalCoefficients
        (Set.singleton_subset_iff.mpr (γ.source ▸ hγ 0)) r ≫
      TauCeti.localHomologyMap rationalCoefficients (graphSliceMap y₀)
        (graphSliceMap_support u y₀ (Set.mem_singleton _)) r =
    TauCeti.localHomologyRestriction rationalCoefficients
        (Set.singleton_subset_iff.mpr (γ.target ▸ hγ 1)) r ≫
      TauCeti.localHomologyMap rationalCoefficients (graphSliceMap y₁)
        (graphSliceMap_support u y₁ (Set.mem_singleton _)) r := by
  rw [TauCeti.localHomologyRestriction_comp_localHomologyMap,
      TauCeti.localHomologyRestriction_comp_localHomologyMap]
  exact graph_slice_relative_homotopy u γ K hγ r

theorem graph_local_transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space X] [ChartedSpace E X]
    (u : C(Y,X)) {y₀ y₁ : Y} (γ : Path y₀ y₁)
    (φ : OpenPartialHomeomorph X E) {B : Set E} (hB : Convex ℝ B)
    (hc : IsCompact B) (ht : B ⊆ φ.target) (hγ : ∀ t : I, u (γ t) ∈ φ.symm '' B)
    (r : ℕ) :
    TauCeti.localHomologyTransport rationalCoefficients X E r
        (Path.Homotopic.Quotient.mk (γ.map u.continuous) :
          FundamentalGroupoid.mk (u y₀) ⟶ FundamentalGroupoid.mk (u y₁)) ≫
      TauCeti.localHomologyMap rationalCoefficients (graphSliceMap y₁)
        (graphSliceMap_support u y₁ (Set.mem_singleton _)) r =
    TauCeti.localHomologyMap rationalCoefficients (graphSliceMap y₀)
      (graphSliceMap_support u y₀ (Set.mem_singleton _)) r := by
  let K := φ.symm '' B
  have hx : u y₀ ∈ K := γ.source ▸ hγ 0
  obtain ⟨z,hz,hzx⟩ := show u y₀ ∈ K from hx
  have hp : u y₀ ∈ φ.source := hzx ▸ φ.map_target (ht hz)
  have hpx : φ (u y₀) ∈ B := by
    rw [← hzx,φ.right_inv (ht hz)]
    exact hz
  let e := TauCeti.localHomologyRestriction rationalCoefficients
    (Set.singleton_subset_iff.mpr (show u y₀ ∈ K from ⟨z,hz,hzx⟩)) r
  let : IsIso e := TauCeti.isIso_localHomologyRestriction_symm_image rationalCoefficients φ
    (hB.starConvex hpx) hc ht hp hpx r
  have hγ' : ∀ t : I, (γ.map u.continuous) t ∈ K := hγ
  have hcomp := TauCeti.localHomologyRestriction_comp_localHomologyTransport
    rationalCoefficients φ hB hc ht (γ.map u.continuous) hγ' r
  apply (cancel_epi e).mp
  rw [← Category.assoc]
  erw [hcomp]
  exact (graph_local_comparison u γ K hγ r).symm

end KingWalterExperiment
