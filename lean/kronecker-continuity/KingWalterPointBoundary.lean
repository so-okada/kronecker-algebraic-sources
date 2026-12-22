import KingWalterFrameGraph

/-! Evaluation of the difference of pole pullbacks at an isolated
zero. The boundary is taken for the chart and the complement of the point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
  (q : X ⟶ TopCat.of Z) (s : X → V)
  (hs : Continuous (fun x => (⟨q x,s x⟩ : A.TotalSpace))) (U : Set X)
  (t : U → E ≃ₗ[ℂ] V)
  (ht : ∀ e, Continuous (fun p : U => (⟨q p.val,t p e⟩ : A.TotalSpace)))

def omitPoint {X : TopCat.{0}} (a : X) : Set X := {x | x ≠ a}

theorem point_cover {X : TopCat.{0}} (U : Set X) (p : U) (x : X) :
    x ∈ U ∨ x ∈ omitPoint p.val := by
  by_cases h : x = p.val
  · exact Or.inl (h.symm ▸ p.property)
  · exact Or.inr h

theorem omitPoint_open {X : TopCat.{0}} [T2Space X] (a : X) : IsOpen (omitPoint a) :=
  isOpen_ne_fun continuous_id continuous_const

abbrev pointBoundary {X : TopCat.{0}} [T2Space X] (U : Set X) (ho : IsOpen U) (p : U)
    (n : ℕ) := mvBoundary X U (omitPoint p.val) ho (omitPoint_open p.val) (point_cover U p) n

include hs ht in
theorem point_evaluation [T2Space X] [CompactSpace X] [ContractibleSpace U]
    (ho : IsOpen U) (p : U) (hz : ∀ x, s x = 0 → x = p.val)
    (k : TopCat.of (U ∩ omitPoint p.val : Set X) ⟶ TopCat.of (nonzeroVectors E))
    (hk : ∀ x, (k x).val = (t (overlapLeft X U (omitPoint p.val) x)).symm (s x.val))
    (n : ℕ) (d : Dual ℚ (Homology (poleSpace A) (n+1)))
    (hd : ∃ z, d (inducedQ (poleAt A (q p.val)) (n+1) z) = 1) :
    ∃ ν : Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n), ν ≠ 0 ∧
      ∀ z, d (inducedQ (q ≫ poleMap A 1 one_ne_zero) (n+1) z) -
           d (inducedQ (q ≫ poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) (n+1) z) =
        ν (inducedQ k n (pointBoundary U ho p n z)) := by
  obtain ⟨w,hw,_,hsu,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := p.val)) ho (Set.singleton_subset_iff.mpr p.property)
  have hw' (x) (h : s x = 0) : w x = 1 := by
    rw [hz x h]
    exact hw (Set.mem_singleton _)
  let W := (tsupport w)ᶜ
  have hp : IsOpen W := (isClosed_tsupport w).isOpen_compl
  have hc (x : X) : x ∈ U ∨ x ∈ W := by
    by_cases h : x ∈ tsupport w
    · exact Or.inl (hsu h)
    · exact Or.inr h
  have hv (x : X) (hx : x ∈ W) : w x = 0 := by
    by_contra h
    exact hx (subset_closure (show x ∈ Function.support w from h))
  have hm : Set.MapsTo (𝟙 X) W (omitPoint p.val) := by
    intro x hx
    change x ≠ p.val
    rintro rfl
    exact one_ne_zero ((hw (Set.mem_singleton _)).symm.trans (hv _ hx))
  have hu : Set.MapsTo (𝟙 X) U U := fun _ h => h
  let j := restrictQ (𝟙 X) (hu.inter_inter hm)
  let v := frameValue A q s hs U t ht
  have he (x : U) (hx : v x = 0) : w x.val = 1 := by
    apply hw'
    exact (t x).symm.injective (hx.trans (map_zero _).symm)
  let f := sectionHeight A q s hs w hw' 1 one_ne_zero
  let g := sectionHeight A q s hs w hw' (-1) (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨ν,hν,H⟩ := graph_variation U v w he W ho hp hc hv (j ≫ k)
    (fun x => hk (j x)) f g (frameGraph A q U t ht)
    (frameGraph_height A q s hs U t ht w hw' he _ _)
    (frameGraph_height A q s hs U t ht w hw' he _ _)
    (height_agree A q s hs w hw' W hv) p n d (frameGraph_nonzero A q U t ht p _ d hd)
  refine ⟨ν,hν,fun z => ?_⟩
  have hnat : inducedQ j n (mvBoundary X U W ho hp hc n z) = pointBoundary U ho p n z := by
    have h := mv_naturality (𝟙 X) hu hm ho hp hc ho (omitPoint_open p.val) (point_cover U p) n z
    rw [inducedQ_id] at h
    exact h
  rw [inducedQ_homotopic (q ≫ poleMap A 1 one_ne_zero) f (height_homotopy A q s hs w hw' _ _),
    inducedQ_homotopic (q ≫ poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) g
      (height_homotopy A q s hs w hw' _ _),H,← inducedQ_comp,hnat]

end KingWalterExperiment
