import KingWalterPoleUnion

/-! Finite gluing on the compact base yields a class with a
prescribed restriction on every fiber, normalized at the south section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable [FiniteDimensional ℂ V] {n : ℕ} (hn : 0 < n)
    (hd : fiberDetection (suspendedFiber V) n)
    (μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n))

include hn hd in
theorem extendsFiber_finite (s : Finset ι) :
    extendsFiber A (⋃ i ∈ s, A.baseSet i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    intro x
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨h,_⟩ := Set.mem_iUnion.mp hi
    exact False.elim (Finset.notMem_empty i h)
  | @insert i s _ ih =>
    have hu : (⋃ j ∈ insert i s, A.baseSet j) = (⋃ j ∈ s, A.baseSet j) ∪ A.baseSet i := by
      ext x
      simp only [Set.mem_iUnion,Set.mem_union,Finset.mem_insert]
      constructor
      · rintro ⟨j,h,hx⟩
        rcases h with rfl | hj
        · exact Or.inr hx
        · exact Or.inl ⟨j,hj,hx⟩
      · rintro (⟨j,hj,hx⟩ | hx)
        · exact ⟨j,Or.inr hj,hx⟩
        · exact ⟨i,Or.inl rfl,hx⟩
    rw [hu]
    exact extendsFiber_union A _ _ (isOpen_iUnion fun j => isOpen_iUnion fun _ => A.isOpen_baseSet j)
      (A.isOpen_baseSet i) i Set.Subset.rfl hn hd ih

include hn hd in
theorem extend_pole_class [CompactSpace Z] :
    ∃ a : Dual ℚ (Homology (poleSpace A) n),
      (∀ x z, a (inducedQ (poleAt A x) n z) = μ z) ∧
      ∀ z, a (inducedQ (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) n z) = 0 := by
  classical
  have hc : Set.univ ⊆ ⋃ i, A.baseSet i :=
    fun x _ => Set.mem_iUnion.mpr ⟨A.indexAt x,A.mem_baseSet_at x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover A.baseSet A.isOpen_baseSet hc
  let U := ⋃ i ∈ s, A.baseSet i
  have hm (x : Z) : x ∈ U := hs (Set.mem_univ x)
  obtain ⟨a,ha,ht⟩ := normalize_fiber A U hn (extendsFiber_finite A hn hd μ s)
  let f : poleSpace A ⟶ TopCat.of (poleOver A U) :=
    TopCat.ofHom ⟨fun p => ⟨p,hm _⟩,continuous_id.subtype_mk _⟩
  let j : TopCat.of Z ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun x => ⟨x,hm x⟩,continuous_id.subtype_mk _⟩
  refine ⟨a.comp (inducedQ f n),?_,?_⟩
  · intro x z
    rw [LinearMap.comp_apply,inducedQ_comp]
    exact ha ⟨x,hm x⟩ z
  · intro z
    rw [LinearMap.comp_apply,inducedQ_comp,
      show poleMap A (-1) (neg_ne_zero.mpr one_ne_zero) ≫ f = j ≫ southOver A U from rfl,
      ← inducedQ_comp,ht]

end KingWalterExperiment
