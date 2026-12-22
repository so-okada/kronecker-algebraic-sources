import KroneckerExampleTree
import KroneckerSaturatedBlockData
import KroneckerManuscriptBipartiteStability

/-! Example 7.34 (`ex:zero-sum-two-sinks`, p. 113): the actual colored tree,
quiver, zero-sum spaces, arrow maps, total dimensions, stability, and slots.
The original sink order is `(v,a₁,b₁,a₂,b₂)`; sources are `(u₁,u₂)`. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerExampleZeroSum
open KroneckerExampleTree KroneckerManuscriptQuiverDefinitions
open KroneckerReflectionKernel KroneckerLinearCoverBlocks
open KroneckerSaturatedBlockData KroneckerRetainedReflectionKernels
open KroneckerManuscriptBipartiteStability
open Graph.ColoredSourceTrivalentTree Module
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

def color (i : Fin 2) (j : Fin 5) : Fin 3 :=
  (![![0,1,2,0,0],![1,0,0,0,2]] : Fin 2 → Fin 5 → Fin 3) i j

@[reducible] def T : Graph.ColoredSourceTrivalentTree where
  Source := Fin 2
  Sink := Fin 5
  incidence := KroneckerExampleTree.incidence
  tree := KroneckerExampleTree.tree
  source_degree i := by simpa only [Nat.card_eq_fintype_card] using KroneckerExampleTree.source_degree i
  color e := color e.val.1 e.val.2
  proper_source := by
    intro i j k hj hk hne
    change color i j ≠ color i k
    change KroneckerExampleTree.incidence i j at hj
    change KroneckerExampleTree.incidence i k at hk
    unfold KroneckerExampleTree.incidence at hj hk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [color, Fin.ext_iff] at *
  proper_sink := by
    intro i k j hj hk hne
    change color i j ≠ color k j
    change KroneckerExampleTree.incidence i j at hj
    change KroneckerExampleTree.incidence k j at hk
    unfold KroneckerExampleTree.incidence at hj hk
    fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num [color, Fin.ext_iff] at *

theorem colors :
    color 0 0 = 0 ∧ color 0 1 = 1 ∧ color 0 2 = 2 ∧
    color 1 0 = 1 ∧ color 1 3 = 0 ∧ color 1 4 = 2 := by decide

def v : T.InternalSink := ⟨0, by
  change 2 ≤ Fintype.card {i // incidence i 0}
  rw [sink_degree]
  norm_num⟩

theorem internal_only (j : T.InternalSink) : j = v := by
  apply Subtype.ext
  have h := j.property
  change 2 ≤ Fintype.card {i // incidence i j.val} at h
  rw [sink_degree] at h
  split_ifs at h with hj
  · exact hj
  · omega


def arrow (i : Fin 2) : T.Q.1.Edge := ⟨(v,i), Or.inl rfl⟩

theorem arrows_exhaustive (e : T.Q.1.Edge) : e = arrow e.val.2 := by
  apply Subtype.ext
  exact Prod.ext (internal_only e.val.1) rfl

theorem arrow_endpoints (i : Fin 2) :
    T.Q.1.source (arrow i) = .inl v ∧ T.Q.1.target (arrow i) = .inr i := ⟨rfl,rfl⟩

theorem arrow_colors : T.Q.QCol (arrow 0) = 0 ∧ T.Q.QCol (arrow 1) = 1 := by
  decide

def neighborEquiv : {i : Fin 2 // incidence i 0} ≃ Fin 2 where
  toFun := Subtype.val
  invFun i := ⟨i, Or.inl rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

def point (t : ℂ) : T.ZS.Space (.inl v) :=
  ⟨fun i => (![t,-t] : Fin 2 → ℂ) i.val, by
    change (∑ i : {i : Fin 2 // incidence i 0}, (![t,-t] : Fin 2 → ℂ) i.val) = 0
    rw [← Equiv.sum_comp neighborEquiv.symm]
    simp [neighborEquiv, Fin.sum_univ_succ]⟩

theorem arrow_maps (t : ℂ) :
    T.ZS.arrow (arrow 0) (point t) = t ∧
    T.ZS.arrow (arrow 1) (point t) = -t := ⟨rfl,rfl⟩

theorem coordinates (x : T.ZS.Space (.inl v)) : ∃! t : ℂ, point t = x := by
  have hx := x.property
  change (∑ i : {i : Fin 2 // incidence i 0}, x.val i) = 0 at hx
  rw [← Equiv.sum_comp neighborEquiv.symm] at hx
  simp [neighborEquiv, Fin.sum_univ_succ] at hx
  refine ⟨x.val ⟨0, Or.inl rfl⟩, ?_, ?_⟩
  · apply Subtype.ext
    funext i
    rcases i with ⟨i,hi⟩
    fin_cases i
    · rfl
    · change -x.val ⟨0, Or.inl rfl⟩ = x.val ⟨1,hi⟩
      linear_combination -hx
  · intro t ht
    exact congrArg (fun y => y.val ⟨0, Or.inl rfl⟩) ht

@[reducible] def data : SaturatedBlockData where
  sources := 2
  sinks := 5
  sources_ge_two := by decide
  incidence := KroneckerExampleTree.incidence
  tree := KroneckerExampleTree.tree
  saturated := KroneckerExampleTree.source_degree
  coloring := {
    color := fun i j _ => color i j
    at_source := by
      intro i j k h
      apply Subtype.ext
      by_contra hne
      exact T.proper_source i j.val k.val j.property k.property hne h
    at_sink := by
      intro j i k h
      apply Subtype.ext
      by_contra hne
      exact T.proper_sink i.val k.val j i.property k.property hne h }

theorem source_dimension : finrank ℂ (T.ZS.Space (.inl v)) = 1 := by
  change finrank ℂ (Kernel {i : Fin 2 // incidence i 0}) = 1
  rw [KroneckerSupportedReflectionKernel.kernel_dimension_all, sink_degree]
  norm_num

theorem sink_dimension (i : Fin 2) : finrank ℂ (T.ZS.Space (.inr i)) = 1 :=
  finrank_self ℂ

theorem source_dim (R : Representation T.Q.1) :
    R.SrcDim T.bipartition = ∑ j : T.InternalSink, finrank ℂ (R.Space (.inl j)) := by
  simp [Representation.SrcDim, Representation.dimension, bipartition, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro j _
  exact ite_eq_left ⟨j.val, j.property, rfl⟩

theorem sink_dim (R : Representation T.Q.1) :
    R.SnkDim T.bipartition = ∑ i : Fin 2, finrank ℂ (R.Space (.inr i)) := by
  simp [Representation.SnkDim, Representation.dimension, bipartition, Fintype.sum_sum_type]

theorem total_dimension : T.ZS.SrcDim T.bipartition = 1 ∧ T.ZS.SnkDim T.bipartition = 2 := by
  constructor
  · rw [source_dim]
    have hu : (Finset.univ : Finset T.InternalSink) = {v} := by
      ext j
      simp [internal_only j]
    rw [hu]
    simpa using source_dimension
  · rw [sink_dim]
    change (∑ i : Fin 2, finrank ℂ ℂ) = 2
    norm_num

def subrepBlock (W : T.ZS.SubRep) : BlockSubrep (supportedBlock data) where
  source j := W.space (.inl j)
  sink i := W.space (.inr i)
  invariant := by
    intro j i x hx
    change (if h : incidence i j.val then projection ⟨i,h⟩ else 0) x ∈ _
    split_ifs with h
    · exact W.invariant ⟨(j,i),h⟩ x hx
    · exact (W.space (.inr i)).zero_mem

theorem subrep_source_dim (W : T.ZS.SubRep) :
    W.toRepresentation.SrcDim T.bipartition = sourceSize (subrepBlock W) := by
  rw [source_dim]
  unfold sourceSize
  apply Fintype.sum_equiv (Equiv.refl _)
  intro j
  rfl

theorem subrep_sink_dim (W : T.ZS.SubRep) :
    W.toRepresentation.SnkDim T.bipartition = sinkSize (subrepBlock W) := by
  rw [sink_dim]
  unfold sinkSize
  apply Fintype.sum_equiv (Equiv.refl _)
  intro i
  rfl

/-- Example 7.34. Stability of the zero-sum representation in the two-sink example. -/
theorem stability : Stable T.bipartition T.ZS (Set.toFinite _) := by
  unfold Stable weight
  simp only [Representation.finiteSrcDim_eq, Representation.finiteSnkDim_eq,
    total_dimension.1, total_dimension.2]
  refine ⟨by norm_num, ?_⟩
  intro W hn hp
  rw [positiveWeight_pos_iff]
  rw [subrep_source_dim, subrep_sink_dim] at hn hp ⊢
  have h := supported_block_defect data (subrepBlock W) hn
  omega

theorem vacant_at_sink (i : Fin 2) (d : Fin 3) :
    (.inr i, d) ∈ T.Q.ColVacSlot T.bipartition ↔ d ≠ T.Q.QCol (arrow i) := by
  constructor
  · intro h
    exact Ne.symm (h.2 (arrow i) rfl)
  · intro h
    refine ⟨⟨i,rfl⟩, ?_⟩
    intro e he
    have hi : e.val.2 = i := Sum.inr.inj he
    rw [arrows_exhaustive e, hi]
    exact Ne.symm h

theorem vacant_slots : T.Q.ColVacSlot T.bipartition =
    {(.inr (0 : Fin 2), (1 : Fin 3)), (.inr 0, 2), (.inr 1, 0), (.inr 1, 2)} := by
  ext ⟨x,d⟩
  cases x with
  | inl j => simp [ColoredQuiver.ColVacSlot, bipartition]
  | inr i =>
    rw [vacant_at_sink]
    fin_cases i <;> fin_cases d <;> simp [arrow_colors]

theorem leaves_and_slots :
    Fintype.card {i // incidence i (1 : Fin 5)} = 1 ∧ color 0 1 = 1 ∧
    Fintype.card {i // incidence i (2 : Fin 5)} = 1 ∧ color 0 2 = 2 ∧
    Fintype.card {i // incidence i (3 : Fin 5)} = 1 ∧ color 1 3 = 0 ∧
    Fintype.card {i // incidence i (4 : Fin 5)} = 1 ∧ color 1 4 = 2 := by
  norm_num [sink_degree, color]

/-- The tree has seven vertices and six edges, and the vertex v has degree two. -/
theorem tree_figure_counts :
    Fintype.card (Fin 2 ⊕ Fin 5) = 7 ∧
    (∑ i : Fin 2, Fintype.card {j // incidence i j}) = 6 ∧
    Fintype.card {i // incidence i (0 : Fin 5)} = 2 := by
  refine ⟨by norm_num [Fintype.card_sum],?_,?_⟩
  · simp [source_degree]
  · norm_num [sink_degree]

theorem tree_figure_colors :
    [color 0 0,color 1 0,color 0 1,color 0 2,color 1 3,color 1 4] = [0,1,1,2,0,2] ∧
    [T.Q.QCol (arrow 0),T.Q.QCol (arrow 1)] = [0,1] := by
  rw [arrow_colors.1,arrow_colors.2]
  exact ⟨rfl,rfl⟩

end KroneckerExampleZeroSum
