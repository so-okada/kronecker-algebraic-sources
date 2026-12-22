import KingWalterRelativeGraph

/-! The relative moving-graph maps form a parallel family along
every parameter path class. Cover generation of the fundamental groupoid
upgrades the compact convex chart comparison to arbitrary paths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module Set Metric Topology
open DifferentialGeometry.Homology KroneckerOrdinarySingularEuler KingDimcaExperiment
open scoped unitInterval

variable {Y X E : Type} [TopologicalSpace Y] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space X] [ChartedSpace E X]

def graphLocalAt (u : C(Y,X)) (y : Y) (r : ℕ) :
    TauCeti.localHomology rationalCoefficients {u y} r ⟶
      TauCeti.localHomology rationalCoefficients (movingGraph u) r :=
  TauCeti.localHomologyMap rationalCoefficients (graphSliceMap y)
    (graphSliceMap_support u y (Set.mem_singleton _)) r

theorem graph_local_transport_all (u : C(Y,X)) (r : ℕ)
    {y₀ y₁ : FundamentalGroupoid Y} (f : y₀ ⟶ y₁) :
    TauCeti.localHomologyTransport rationalCoefficients X E r
      ((FundamentalGroupoid.map u).map f) ≫ graphLocalAt u y₁.as r =
        graphLocalAt u y₀.as r := by
  let T (a b : FundamentalGroupoid Y) (g : a ⟶ b) :=
    TauCeti.localHomologyTransport rationalCoefficients X E r
      ((FundamentalGroupoid.map u).map g)
  let S : Subgroupoid (FundamentalGroupoid Y) :=
    { arrows a b := {g | T a b g ≫ graphLocalAt u b.as r = graphLocalAt u a.as r}
      inv {a b g} hg := by
        change T a b g ≫ graphLocalAt u b.as r = graphLocalAt u a.as r at hg
        change T b a (Groupoid.inv g) ≫ graphLocalAt u a.as r = graphLocalAt u b.as r
        erw [← hg, ← Category.assoc]
        dsimp [T]
        rw [← TauCeti.localHomologyTransport_comp, ← Functor.map_comp]
        erw [Groupoid.inv_comp, (FundamentalGroupoid.map u).map_id b,
          TauCeti.localHomologyTransport_id, Category.id_comp]
      mul {a b c g} hg {h} hh := by
        change T a b g ≫ graphLocalAt u b.as r = graphLocalAt u a.as r at hg
        change T b c h ≫ graphLocalAt u c.as r = graphLocalAt u b.as r at hh
        change T a c (g ≫ h) ≫ graphLocalAt u c.as r = graphLocalAt u a.as r
        have hc : T a c (g ≫ h) = T a b g ≫ T b c h := by
          dsimp [T]
          rw [Functor.map_comp, TauCeti.localHomologyTransport_comp]
        erw [hc, Category.assoc, hh, hg] }
  have hex (x : X) : ∃ B : Set E, Convex ℝ B ∧ IsCompact B ∧
      B ⊆ (chartAt E x).target ∧ (chartAt E x).symm '' B ∈ 𝓝 x := by
    let φ := chartAt E x
    obtain ⟨ε,hε,hεφ⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (mem_chart_target E x)
    let B := closedBall (φ x) (ε/2)
    have hBφ : B ⊆ φ.target :=
      (closedBall_subset_ball (half_lt_self hε)).trans hεφ
    have hN := φ.symm.image_mem_nhds (mem_chart_target E x)
      (closedBall_mem_nhds (φ x) (half_pos hε))
    rw [φ.left_inv (mem_chart_source E x)] at hN
    exact ⟨B,convex_closedBall _ _,isCompact_closedBall _ _,hBφ,hN⟩
  choose B hBconv hBcomp hBtarget hBnhds using hex
  let U : X → Set Y := fun x => u ⁻¹' ((chartAt E x).symm '' B x)
  have hU (y : Y) : ∃ x, U x ∈ 𝓝 y :=
    ⟨u y,u.continuous.continuousAt.preimage_mem_nhds (hBnhds (u y))⟩
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top hU]
    refine iSup_le fun x => ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨⟨a⟩,⟨b⟩,g⟩ -
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ =>
      let γ' := γ.map continuous_subtypeVal
      have hγ' (t : I) : u (γ' t) ∈ (chartAt E x).symm '' B x := (γ t).property
      exact graph_local_transport u γ' (chartAt E x) (hBconv x)
        (hBcomp x) (hBtarget x) hγ' r
  have hf : f ∈ S.arrows y₀ y₁ := by rw [hS]; trivial
  exact hf

/-- A degree-one normalization determines a unique local element in a
one-dimensional rational vector space. -/
theorem local_unit_unique {V : Type} [AddCommGroup V] [Module ℚ V]
    (e : V ≃ₗ[ℚ] ℚ) (ℓ : V →ₗ[ℚ] ℚ) {v w : V}
    (hv : ℓ v = 1) (hw : ℓ w = 1) : v = w := by
  have hn : e v ≠ 0 := by
    intro h
    have hz : v = 0 := e.injective (h.trans (map_zero e).symm)
    rw [hz,map_zero] at hv
    exact zero_ne_one hv
  let a : ℚ := e w / e v
  have he : a • v = w := by
    apply e.injective
    rw [map_smul]
    change e w / e v * e v = e w
    exact div_mul_cancel₀ _ hn
  have ha : a = 1 := by
    have h := congrArg ℓ he
    rw [map_smul,hv,hw,smul_eq_mul,mul_one] at h
    exact h
  simpa [ha] using he

/-- A relative functional supported on the diagonal that evaluates to
one on a local class at every point supplies a parallel local orientation.
No existing fundamental class is used in this step. -/
theorem parallel_of_diagonal_functional (r : ℕ) (hr : finrank ℝ E = r)
    (η : Dual ℚ (TauCeti.localHomology rationalCoefficients
      (movingGraph (ContinuousMap.id X)) r : ModuleCat ℚ))
    (hη : ∀ x : X, ∃ z : (TauCeti.localHomology rationalCoefficients {x} r : ModuleCat ℚ),
      η (graphLocalAt (ContinuousMap.id X) x r z) = 1) :
    ∃ α : ∀ x : X, (TauCeti.localHomology rationalCoefficients {x} r : ModuleCat ℚ),
      (∀ x, α x ≠ 0) ∧
      ∀ {x y : FundamentalGroupoid X} (f : x ⟶ y),
        TauCeti.localHomologyTransport rationalCoefficients X E r f (α x.as) = α y.as := by
  choose α hα using hη
  refine ⟨α,?_,?_⟩
  · intro x hx
    have h := hα x
    rw [hx] at h
    exact zero_ne_one ((map_zero (η.comp (graphLocalAt (ContinuousMap.id X) x r).hom)).symm.trans h)
  · intro x y f
    let ℓ := η.comp (graphLocalAt (ContinuousMap.id X) y.as r).hom
    let e := TauCeti.localHomologySingletonLinearEquiv rationalCoefficients hr
      (LinearEquiv.refl ℚ ℚ) y.as
    apply local_unit_unique e ℓ
    · have h := graph_local_transport_all (E := E) (ContinuousMap.id X) r f
      have hm : (FundamentalGroupoid.map (ContinuousMap.id X)).map f = f := by
        induction f using Path.Homotopic.Quotient.ind with
        | mk γ =>
          have he : γ.map (ContinuousMap.id X).continuous = γ := by
            ext t
            rfl
          exact congrArg Path.Homotopic.Quotient.mk he
      rw [hm] at h
      have hh := ConcreteCategory.congr_hom h (α x.as)
      change η (graphLocalAt (ContinuousMap.id X) y.as r
        (TauCeti.localHomologyTransport rationalCoefficients X E r f (α x.as))) = 1
      rw [show graphLocalAt (ContinuousMap.id X) y.as r
          (TauCeti.localHomologyTransport rationalCoefficients X E r f (α x.as)) =
          graphLocalAt (ContinuousMap.id X) x.as r (α x.as) from hh]
      exact hα x.as
    · exact hα y.as

end KingWalterExperiment
