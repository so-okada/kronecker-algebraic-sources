import ConnectedReduction

/-!
# Homology of neighborhoods

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment

open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Set Metric

/-- A homotopy left inverse suffices, even for noncompact spaces. -/
theorem admissible_of_domination {X Y : TopCat.{0}} (f : C(X, Y)) (g : C(Y, X))
    (h : ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id X))
    (hy : Admissible Y) : Admissible X := by
  have inj (n : ℕ) : ∃ i : Homology X n →ₗ[ℚ] Homology Y n, Function.Injective i := by
    let H := (singularHomologyFunctor (ModuleCat ℚ) n).obj rationalCoefficients
    let a : X ⟶ Y := TopCat.ofHom f
    let b : Y ⟶ X := TopCat.ofHom g
    have ht : TopCat.Homotopy (a ≫ b) (𝟙 X) := Classical.choice h
    have eq : H.map a ≫ H.map b = 𝟙 (H.obj X) := by
      rw [← H.map_comp, ← H.map_id]
      exact ht.congr_homologyMap_singularChainComplexFunctor rationalCoefficients n
    refine ⟨(H.map a).hom, Function.LeftInverse.injective (g := (H.map b).hom) ?_⟩
    intro x
    exact congrArg (fun u : H.obj X ⟶ H.obj X => u.hom x) eq
  obtain ⟨b, hb⟩ := admissible_exists_homology_bound Y hy
  apply admissible_of_homology_bound X _ b
  · intro n hn
    obtain ⟨i, hi⟩ := inj n
    let := hb n hn
    exact ⟨fun x y => hi (Subsingleton.elim _ _)⟩
  · intro n
    obtain ⟨i, hi⟩ := inj n
    let := hy.1 n
    exact FiniteDimensional.of_injective i hi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite unions of open convex sets have finite rational homology. -/
theorem convex_union_admissible {ι : Type} (U : ι → Set E) (S : Finset ι)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i)) :
    Admissible (TopCat.of (⋃ i ∈ S, U i)) := by
  apply admissible_biUnion_finset (TopCat.of E) U S (fun i _ => ho i)
  intro T _ _
  rcases (⋂ i ∈ T, U i).eq_empty_or_nonempty with he | hn
  · rw [he]
    exact empty_admissible _
  have cv : Convex ℝ (⋂ i ∈ T, U i) :=
    convex_iInter fun i => convex_iInter fun _ => hc i
  obtain ⟨x, hx⟩ := hn
  let : ContractibleSpace (⋂ i ∈ T, U i) :=
    (cv.starConvex hx).contractibleSpace ⟨x, hx⟩
  exact contractible_admissible _

/-- Arbitrarily tight admissible open neighborhoods of compact sets.
No regularity assumption on the compact set is required. -/
theorem compact_admissible_neighborhood {K U : Set E} (hk : IsCompact K)
    (ho : IsOpen U) (hku : K ⊆ U) :
    ∃ V : Set E, K ⊆ V ∧ V ⊆ U ∧ IsOpen V ∧ Admissible (TopCat.of V) := by
  choose r hr using fun x : K => Metric.isOpen_iff.mp ho x.val (hku x.property)
  let B := fun x : K => ball x.val (r x)
  have cover : K ⊆ ⋃ x : K, B x :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩).1⟩
  obtain ⟨S, hs⟩ := hk.elim_finite_subcover B (fun _ => isOpen_ball) cover
  exact ⟨_, hs, iUnion₂_subset fun i _ => (hr i).2,
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball,
    convex_union_admissible B S (fun _ => isOpen_ball) (fun i => convex_ball i.val (r i))⟩

/-- Only the image of the compression needs a neighborhood on which the
return map extends. It need not fix points outside the compact core. -/
theorem admissible_of_compact_compression {X : TopCat.{0}} {K U : Set E}
    (hk : IsCompact K) (ho : IsOpen U) (hku : K ⊆ U)
    (f : C(X, U)) (hf : ∀ x, (f x).val ∈ K) (g : C(U, X))
    (h : ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id X)) :
    Admissible X := by
  obtain ⟨V, hkv, hvu, _, hv⟩ := compact_admissible_neighborhood hk ho hku
  let a : C(X, V) := ⟨fun x => ⟨(f x).val, hkv (hf x)⟩,
    (continuous_subtypeVal.comp f.continuous).subtype_mk _⟩
  let b : C(V, U) := ⟨fun x => ⟨x.val, hvu x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  exact admissible_of_domination (Y := TopCat.of V) a (g.comp b) h hv

theorem compact_neighborhood_retract_admissible {K U : Set E}
    (hk : IsCompact K) (ho : IsOpen U) (hku : K ⊆ U)
    (g : C(U, K)) (hg : ∀ x : K, g ⟨x.val, hku x.property⟩ = x) :
    Admissible (TopCat.of K) := by
  let f : C(K, U) := ⟨fun x => ⟨x.val, hku x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  apply admissible_of_compact_compression (X := TopCat.of K) hk ho hku f (fun x => x.property) g
  have eq : g.comp f = ContinuousMap.id K := ContinuousMap.ext hg
  rw [eq]

end KingDimcaExperiment

#print axioms KingDimcaExperiment.admissible_of_domination
#print axioms KingDimcaExperiment.convex_union_admissible
#print axioms KingDimcaExperiment.compact_admissible_neighborhood
#print axioms KingDimcaExperiment.admissible_of_compact_compression
#print axioms KingDimcaExperiment.compact_neighborhood_retract_admissible
