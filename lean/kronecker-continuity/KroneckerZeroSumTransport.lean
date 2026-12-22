import KroneckerManuscriptEulerForms
import KroneckerManuscriptBlockStatements
import KroneckerGluingWeightHelpers
import KroneckerManuscriptBipartiteStability
import KroneckerManuscriptMarkedClasses
import KroneckerManuscriptTreeBridge

/-! The source spaces of Q are indexed by the sinks of degree at least two of the original tree.
All subspaces below are arbitrary complex subspaces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerManuscriptQuiverDefinitions.Graph.ColoredSourceTrivalentTree
open Module KroneckerLinearCoverBlocks KroneckerRetainedReflectionKernels
open KroneckerRetainedBlockSupport KroneckerProperColoredReflection
open KroneckerManuscriptBipartiteStability KroneckerGluingWeightHelpers
open KroneckerPositiveGluingWeight KroneckerRetainedVacantSlots
attribute [local instance] Classical.propDecidable Classical.decEq
variable (T : ColoredSourceTrivalentTree)

def incidenceColors : ProperColoring T.incidence where
  color i j h := T.color ⟨(i,j),h⟩
  at_source i j k h := Subtype.ext (by
    by_contra hn
    exact T.proper_source i j.val k.val j.property k.property hn h)
  at_sink j i k h := Subtype.ext (by
    by_contra hn
    exact T.proper_sink i.val k.val j i.property k.property hn h)

theorem three_neighbors (i : T.Source) : Fintype.card {j // T.incidence i j} = 3 := by
  simpa only [Nat.card_eq_fintype_card] using T.source_degree i

theorem source_part_sum (R : Representation T.Q.1) :
    R.SrcDim T.bipartition = ∑ j : T.InternalSink, finrank ℂ (R.Space (.inl j)) := by
  simp [Representation.SrcDim, Representation.dimension, bipartition, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro j _
  exact ite_eq_left ⟨j.val, j.property, rfl⟩

theorem sink_part_sum (R : Representation T.Q.1) :
    R.SnkDim T.bipartition = ∑ i : T.Source, finrank ℂ (R.Space (.inr i)) := by
  simp [Representation.SnkDim, Representation.dimension, bipartition, Fintype.sum_sum_type]

def restrictZS (W : T.ZS.SubRep) : BlockSubrep (retainedBlock T.incidence) where
  source j := W.space (.inl j)
  sink i := W.space (.inr i)
  invariant := by
    intro j i x hx
    by_cases h : T.incidence i j.val
    · have hw := W.invariant ⟨(j,i),h⟩ x hx
      change KroneckerReflectionKernel.projection ⟨i,h⟩ x ∈ W.space (.inr i) at hw
      simpa only [retainedBlock, dite_eq_left h] using hw
    · simp [h]

def extendZS (W : BlockSubrep (retainedBlock T.incidence)) : T.ZS.SubRep where
  space v := match v with
    | .inl j => W.source j
    | .inr i => W.sink i
  invariant := by
    rintro ⟨⟨j,i⟩,h⟩ x hx
    change KroneckerReflectionKernel.projection ⟨i,h⟩ x ∈ W.sink i
    simpa only [retainedBlock, dite_eq_left h] using W.invariant j i x hx

def zsSubrepEquiv : T.ZS.SubRep ≃ BlockSubrep (retainedBlock T.incidence) where
  toFun := T.restrictZS
  invFun := T.extendZS
  left_inv W := by
    have extW : ∀ A B : T.ZS.SubRep, (∀ v, A.space v = B.space v) → A = B := by
      intro A B h
      cases A
      cases B
      congr
      exact funext h
    apply extW
    intro v
    cases v <;> rfl
  right_inv W := KroneckerGluedSubrepEquivalence.block_subrep_ext rfl rfl

theorem zs_subrep_dimensions (W : T.ZS.SubRep) :
    W.toRepresentation.SrcDim T.bipartition = sourceSize (T.zsSubrepEquiv W) ∧
    W.toRepresentation.SnkDim T.bipartition = sinkSize (T.zsSubrepEquiv W) := by
  rw [source_part_sum, sink_part_sum]
  constructor <;> apply Fintype.sum_equiv (Equiv.refl _) <;> intro j <;> rfl

theorem zs_dimensions :
    T.ZS.SrcDim T.bipartition = sourceDimension (retainedBlock T.incidence) ∧
    T.ZS.SnkDim T.bipartition = Fintype.card T.Source := by
  rw [source_part_sum, sink_part_sum]
  constructor
  · unfold sourceDimension
    apply Fintype.sum_equiv (Equiv.refl _)
    intro j
    rfl
  · change (∑ _ : T.Source, finrank ℂ ℂ) = _
    simp

theorem zs_defect : PositiveDefect (retainedBlock T.incidence) :=
  (KroneckerRetainedSubrepresentations.retained_defect_iff T.incidence).mpr
    (KroneckerReflectedLinearBlock.reflected_positive_defect T.tree T.three_neighbors)

/-- Lemma 7.31. Every occupied sink is one-dimensional. -/
theorem zs_source_bound (W : T.ZS.SubRep)
    (hn : 0 < W.toRepresentation.SrcDim T.bipartition + W.toRepresentation.SnkDim T.bipartition) :
    let n := Fintype.card {i : T.Source // finrank ℂ (W.space (.inr i)) = 1}
    1 ≤ n ∧ W.toRepresentation.SrcDim T.bipartition ≤ n - 1 := by
  have hcount : W.toRepresentation.SnkDim T.bipartition =
      Fintype.card {i : T.Source // finrank ℂ (W.space (.inr i)) = 1} := by
    rw [sink_part_sum, Fintype.card_subtype]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have h : finrank ℂ (W.space (.inr i)) ≤ 1 :=
      (W.space (.inr i)).finrank_le.trans (le_of_eq (finrank_self ℂ))
    change finrank ℂ (W.space (.inr i)) = _
    split <;> omega
  obtain ⟨hu,ht⟩ := T.zs_subrep_dimensions W
  rw [hu,ht] at hn
  have hs := T.zs_defect _ hn
  dsimp only
  omega

/-- Lemma 7.32 (`lem:reflected-blocks`, p. 111). Dimensions and stability of T.ZS,
with the Tits equality for the retained block. See `zs_tits_one` for T.Q. -/
theorem zs_stable (hν : 2 ≤ Fintype.card T.Source) :
    T.ZS.SrcDim T.bipartition = Fintype.card T.Source - 1 ∧
    T.ZS.SnkDim T.bipartition = Fintype.card T.Source ∧
    KroneckerCoverTitsForm.titsForm (retainedBlock T.incidence) = 1 ∧
    Stable T.bipartition T.ZS (Set.toFinite _) := by
  let : Nontrivial T.Source := Fintype.one_lt_card_iff_nontrivial.mp hν
  let i : T.Source := Classical.choice inferInstance
  let : Nonempty T.Sink :=
    ⟨(Classical.choice (Fintype.card_pos_iff.mp (show 0 < Fintype.card {j // T.incidence i j}
      by rw [T.three_neighbors]; decide))).val⟩
  have hdim : sourceDimension (retainedBlock T.incidence) = Fintype.card T.Source - 1 := by
    rw [retained_total_dimension]
    exact KroneckerReflectedLinearBlock.reflected_total_source T.incidence T.tree T.three_neighbors
  obtain ⟨hu,ht⟩ := T.zs_dimensions
  refine ⟨hu.trans hdim, ht, KroneckerCoverTitsForm.retained_tits_form _ T.tree T.three_neighbors, ?_⟩
  have hs := KroneckerManuscriptBlockStatements.stable_of_defect _ T.zs_defect
    (by change Fintype.card T.Source = _; omega)
  unfold Stable weight
  simp only [Representation.finiteSrcDim_eq, Representation.finiteSnkDim_eq, hu, ht]
  refine ⟨by omega, ?_⟩
  intro W hn hp
  rw [positiveWeight_pos_iff]
  obtain ⟨h₁,h₂⟩ := T.zs_subrep_dimensions W
  rw [h₁,h₂] at hn hp ⊢
  exact hs _ hn hp

theorem zs_vertex_dimensions (j : T.InternalSink) (i : T.Source) :
    finrank ℂ (T.ZS.Space (.inr i)) = 1 ∧
    ((finrank ℂ (T.ZS.Space (.inl j)) = 1 ∧ Fintype.card {x // T.incidence x j.val} = 2) ∨
     (finrank ℂ (T.ZS.Space (.inl j)) = 2 ∧ Fintype.card {x // T.incidence x j.val} = 3)) := by
  refine ⟨finrank_self ℂ, ?_⟩
  have h := KroneckerProperColoredReflection.colored_sink_degree_le_three T.incidenceColors j.val
  have hl := j.property
  change (finrank ℂ (KroneckerReflectionKernel.Kernel {x // T.incidence x j.val}) = 1 ∧ _) ∨
    (finrank ℂ (KroneckerReflectionKernel.Kernel {x // T.incidence x j.val}) = 2 ∧ _)
  rw [KroneckerSupportedReflectionKernel.kernel_dimension_all]
  omega

theorem zs_generates (hν : 2 ≤ Fintype.card T.Source) (i : T.Source) :
    ∃ (j : T.InternalSink) (h : T.incidence i j.val),
      Function.Surjective (T.ZS.arrow ⟨(j,i),h⟩) := by
  let : Nontrivial T.Source := Fintype.one_lt_card_iff_nontrivial.mp hν
  obtain ⟨j,hj,hcard⟩ := KroneckerReflectedSourceGeneration.nonleaf_neighbor T.incidence T.tree.connected i
  refine ⟨⟨j,hcard⟩,hj,?_⟩
  change Function.Surjective (KroneckerReflectionKernel.projection (ι := {x // T.incidence x j}) ⟨i,hj⟩)
  simpa only [retainedBlock, dite_eq_left hj] using
    retained_projection_surjective T.incidence ⟨j,hcard⟩ i hj

/-- Lemma 7.39. Fullness is equality of the geometric subrepresentation. -/
theorem zs_weight (a₀ : ℕ) (hu : T.ZS.SrcDim T.bipartition = a₀)
    (ht : T.ZS.SnkDim T.bipartition = a₀+1) (W : T.ZS.SubRep)
    (hn : 0 < W.toRepresentation.SrcDim T.bipartition + W.toRepresentation.SnkDim T.bipartition)
    (y : ℝ) (hy : 0 ≤ y) :
    let u := W.toRepresentation.SrcDim T.bipartition
    let t := W.toRepresentation.SnkDim T.bipartition
    y - a₀ ≤ blockWeight y u t ∧ (blockWeight y u t = y - a₀ ↔
      W = T.extendZS (fullBlock (retainedBlock T.incidence))) := by
  obtain ⟨h₁,h₂⟩ := T.zs_subrep_dimensions W
  have hdim := T.zs_dimensions.1.symm.trans hu
  have hcard : Fintype.card (retainedBlock T.incidence).Sink =
      sourceDimension (retainedBlock T.incidence) + 1 := by
    rw [hdim]
    exact T.zs_dimensions.2.symm.trans ht
  dsimp only
  rw [h₁,h₂] at hn ⊢
  rw [← hdim]
  refine ⟨zero_sum_weight_lower T.zs_defect _ hn y hy, ?_⟩
  rw [zero_sum_weight_eq_iff_full T.zs_defect hcard _ hn y hy]
  exact T.zsSubrepEquiv.eq_symm_apply.symm

/-- Definition 7.18(2). The vacant slots of the retained zero-sum block, as used in Lemma 7.33. -/
abbrev Slots := Slot (retainedBlock T.incidence) (retainedColoring T.incidenceColors)

theorem zs_vacant (i : T.Source) (d : Fin 3) :
    (Sum.inr i, d) ∈ T.Q.ColVacSlot T.bipartition ↔
    VacantSlot (retainedBlock T.incidence) (retainedColoring T.incidenceColors) i d := by
  constructor
  · intro hv
    rintro ⟨j,hj,he⟩
    exact hv.2 ⟨(j,i),(retained_support_iff T.incidence j i).mp hj⟩ rfl he
  · intro hv
    refine ⟨⟨i,rfl⟩, ?_⟩
    rintro ⟨⟨j,k⟩,h⟩ hk he
    have hki : k = i := Sum.inr.inj hk
    subst k
    exact hv ⟨j,(retained_support_iff T.incidence j i).mpr h,he⟩

def zsSlotsEquiv : {s // s ∈ T.Q.ColVacSlot T.bipartition} ≃ T.Slots := by
  let f : T.Slots → {s // s ∈ T.Q.ColVacSlot T.bipartition} :=
    fun s => ⟨(.inr s.val.1,s.val.2),(T.zs_vacant _ _).mpr s.property⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Sum.inr.inj (congrArg Prod.fst he)) (show (f x).val.2 = (f y).val.2 from congrArg Prod.snd he))
  · rintro ⟨⟨v,d⟩,hv⟩
    obtain ⟨i,rfl⟩ := hv.1
    exact ⟨⟨(i,d),(T.zs_vacant _ _).mp hv⟩, rfl⟩

/-- Lemma 7.33. The slots of the actual colored quiver correspond to leaves. -/
def zsSlotLeafEquiv : {s // s ∈ T.Q.ColVacSlot T.bipartition} ≃
    {j : T.Sink // Fintype.card {i // T.incidence i j} = 1} :=
  T.zsSlotsEquiv.trans (actualSlotLeafEquiv T.incidenceColors T.three_neighbors)

/-- Identify every arrow before transporting the Euler form. -/
def zsArrowEquiv : T.Q.1.Edge ≃ KroneckerSparseBlockQuiver.Arrow (retainedBlock T.incidence) where
  toFun e := ⟨e.val.1, e.val.2, (retained_support_iff T.incidence _ _).mpr e.property⟩
  invFun a := ⟨(a.1,a.2.val),(retained_support_iff T.incidence _ _).mp a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lemma 7.32 (`lem:reflected-blocks`, p. 111), claim (1b). The Tits form on T.Q. -/
theorem zs_tits_one (hν : 2 ≤ Fintype.card T.Source) :
    T.Q.1.TitsForm (fun v => (T.ZS.dimension v : ℤ)) = 1 := by
  refine Eq.trans ?_ (KroneckerManuscriptEulerForms.block_tits_one
    (retainedBlock T.incidence) (T.zs_stable hν).2.2.1)
  unfold Quiver.TitsForm Quiver.EulerForm
  apply congrArg₂ (· - ·)
  · apply Fintype.sum_equiv (Equiv.refl _)
    intro v
    cases v <;> rfl
  · apply Fintype.sum_equiv T.zsArrowEquiv
    intro e
    rfl

/-- Lemma 7.33(1). Identify the unique neighbor of the prescribed color
and show that it is the leaf returned by the slot bijection. -/
theorem zs_slot_unique_leaf (s : {s // s ∈ T.Q.ColVacSlot T.bipartition}) :
    ∃ i : T.Source, s.val.1 = Sum.inr i ∧
      ∀ j : T.Sink, (Fintype.card {x // T.incidence x j} = 1 ∧
        ∃ h : T.incidence i j, T.color ⟨(i,j),h⟩ = s.val.2) ↔
        j = (T.zsSlotLeafEquiv s).val := by
  obtain ⟨p,rfl⟩ := T.zsSlotsEquiv.symm.surjective s
  let j₀ := actualSlotLeafEquiv T.incidenceColors T.three_neighbors p
  have h₀ := (actual_slot_leaf_incidence T.incidenceColors T.three_neighbors p _).mpr rfl
  have hc := actual_slot_leaf_color T.incidenceColors T.three_neighbors p h₀
  refine ⟨p.val.1,rfl,?_⟩
  intro j
  unfold zsSlotLeafEquiv
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  constructor
  · rintro ⟨_,h,he⟩
    by_contra hn
    exact T.proper_source p.val.1 j j₀.val h h₀ hn (he.trans hc.symm)
  · rintro rfl
    exact ⟨j₀.property,h₀,hc⟩

end KroneckerManuscriptQuiverDefinitions.Graph.ColoredSourceTrivalentTree
