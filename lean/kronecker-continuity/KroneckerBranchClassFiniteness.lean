import KroneckerBranchParentDeletion
import KroneckerIncidencePresentation
import KroneckerLeafCompletionInverse
import KroneckerColoredTableTranspose
import KroneckerTreeLeafEnumerator

/-! Lemma 7.45(1) and Definition 7.46. Restoring the parent gives
weight-preserving equivalences in every degree, including zero.
A pointed table determines the enlarged branch up to
isomorphism. Thus finite tables bound the number of classes even when
representatives use arbitrary finite vertex and edge types. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open KroneckerManuscriptQuiverDefinitions
attribute [local instance] Classical.propDecidable Classical.decEq

namespace KroneckerManuscriptQuiverDefinitions.ColoredBranch
open KroneckerFiniteColoredTables KroneckerColoredIncidenceIso
open KroneckerFiniteBranchObjects KroneckerFiniteBranchClasses KroneckerCanonicalBranchClasses

namespace Data
variable (B : Data)

/-- The extra vertex is the parent. -/
private def vertices : Option (B.Src ⊕ B.Snk) ≃ B.graph.Vert :=
  B.parentDeletedSides.optionCongr.trans (Equiv.optionSubtypeNe B.parent)

private abbrev Cell := {p : B.Src × B.Snk // Incidence B.table p.1 p.2}

private theorem cell_spec (a : B.Cell) :
    ∃ e, B.graph.boundary e = s(a.val.1.val,a.val.2.val) ∧
      B.color e = (coloring B.table).color a.val.1 a.val.2 a.property :=
  (B.table_code a.val.1 a.val.2 _).mp (code_color B.table a.val.1 a.val.2 a.property)

private def cellEdge (a : B.Cell) := (B.cell_spec a).choose

private theorem cell_boundary (a : B.Cell) :
    B.graph.boundary (B.cellEdge a) = s(a.val.1.val,a.val.2.val) :=
  (B.cell_spec a).choose_spec.1

private theorem cell_color (a : B.Cell) :
    B.color (B.cellEdge a) = (coloring B.table).color a.val.1 a.val.2 a.property :=
  (B.cell_spec a).choose_spec.2

private theorem cell_ne (a : B.Cell) : B.cellEdge a ≠ B.parentEdge := by
  intro h
  have he := B.cell_boundary a
  rw [h,B.endpoints] at he
  rcases Sym2.eq_iff.mp he with h'|h'
  · exact a.val.1.property.2 h'.1.symm
  · exact a.val.2.property.2 h'.1.symm

/-- The only edge omitted by the table is the parent edge. -/
private def cells : B.Cell ≃ {e : B.graph.Edge // e ≠ B.parentEdge} := by
  let f : B.Cell → {e : B.graph.Edge // e ≠ B.parentEdge} :=
    fun a => ⟨B.cellEdge a,B.cell_ne a⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have hab : B.cellEdge a = B.cellEdge b := congrArg Subtype.val h
    have he := (B.cell_boundary a).symm.trans
      ((congrArg B.graph.boundary hab).trans (B.cell_boundary b))
    rcases Sym2.eq_iff.mp he with h'|h'
    · exact Subtype.ext (Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2))
    · exact False.elim (Set.disjoint_left.mp B.bipartition.disjoint a.val.1.property.1
        (h'.1.symm ▸ b.val.2.property.1))
  · rintro ⟨e,he⟩
    obtain ⟨u,hu,v,hv,huv⟩ := B.bipartition.endpoints e
    have hp : B.parent ∉ B.graph.boundary e := fun h => he (B.parent_leaf e h)
    let i : B.Src := ⟨u,hu,fun h => hp (by rw [huv,h]; simp)⟩
    let j : B.Snk := ⟨v,hv,fun h => hp (by rw [huv,h]; simp)⟩
    let a : B.Cell := ⟨(i,j),(B.table_adj i j).mpr ⟨e,huv⟩⟩
    exact ⟨a,Subtype.ext (B.tree.choose.2 ((B.cell_boundary a).trans huv.symm))⟩

private def allEdges : Option B.Cell ≃ B.graph.Edge :=
  B.cells.optionCongr.trans (Equiv.optionSubtypeNe B.parentEdge)

private theorem sink_iff (v : B.graph.Vert) :
    v ∈ B.bipartition.sinks ↔ v ∉ B.bipartition.sources := by
  have h : v ∈ B.bipartition.sources ∪ B.bipartition.sinks :=
    B.bipartition.exhaustive.symm ▸ Set.mem_univ v
  exact ⟨fun hv hs => Set.disjoint_left.mp B.bipartition.disjoint hs hv,
    fun hn => Or.resolve_left h hn⟩

private theorem parent_side : B.parent ∈ B.bipartition.sources ↔ IsSink B := by
  obtain ⟨u,hu,v,hv,h⟩ := B.bipartition.endpoints B.parentEdge
  rcases Sym2.eq_iff.mp (B.endpoints.symm.trans h) with he|he
  · exact iff_of_true (he.1.symm ▸ hu) (show B.root ∈ B.bipartition.sinks from he.2.symm ▸ hv)
  · have hp : B.parent ∈ B.bipartition.sinks := he.1.symm ▸ hv
    have hr : B.root ∈ B.bipartition.sources := he.2.symm ▸ hu
    exact iff_of_false ((B.sink_iff _).mp hp) (fun hs => (B.sink_iff _).mp hs hr)

end Data

section Extension
variable {B D : Data} (f : ColoredIso (coloring B.table) (coloring D.table))

private def vertexMap (f : ColoredIso (coloring B.table) (coloring D.table)) :
    B.graph.Vert ≃ D.graph.Vert :=
  B.vertices.symm.trans ((Equiv.sumCongr f.source f.sink).optionCongr.trans D.vertices)

private def cellMap (f : ColoredIso (coloring B.table) (coloring D.table)) : B.Cell ≃ D.Cell :=
  Equiv.subtypeEquiv (Equiv.prodCongr f.source f.sink) (fun p => (f.incidence p.1 p.2).symm)

private def edgeMap (f : ColoredIso (coloring B.table) (coloring D.table)) :
    B.graph.Edge ≃ D.graph.Edge :=
  B.allEdges.symm.trans ((cellMap f).optionCongr.trans D.allEdges)

private theorem map_parent : vertexMap f B.parent = D.parent := by
  change vertexMap f (B.vertices none) = _
  rw [vertexMap,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

private theorem map_source (i : B.Src) : vertexMap f i.val = (f.source i).val := by
  change vertexMap f (B.vertices (some (.inl i))) = _
  rw [vertexMap,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

private theorem map_sink (j : B.Snk) : vertexMap f j.val = (f.sink j).val := by
  change vertexMap f (B.vertices (some (.inr j))) = _
  rw [vertexMap,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

private theorem map_parent_edge : edgeMap f B.parentEdge = D.parentEdge := by
  change edgeMap f (B.allEdges none) = _
  rw [edgeMap,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

private theorem map_cell (a : B.Cell) : edgeMap f (B.cellEdge a) = D.cellEdge (cellMap f a) := by
  change edgeMap f (B.allEdges (some a)) = _
  rw [edgeMap,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

/-- Restore the parent and its edge. A pointed isomorphism of the two
tables extends to an isomorphism on the original enlarged branches. -/
def extendPointedIso (hd : parentColor B = parentColor D)
    (hr : (∃ (h : IsSource B) (k : IsSource D), f.source (B.sourceRoot h) = D.sourceRoot k) ∨
      (∃ (h : IsSink B) (k : IsSink D), f.sink (B.sinkRoot h) = D.sinkRoot k)) :
    Iso B D := by
  have root : vertexMap f B.root = D.root := by
    rcases hr with ⟨h,k,hk⟩|⟨h,k,hk⟩
    · exact (map_source f (B.sourceRoot h)).trans (congrArg Subtype.val hk)
    · exact (map_sink f (B.sinkRoot h)).trans (congrArg Subtype.val hk)
  have src (v : B.graph.Vert) :
      vertexMap f v ∈ D.bipartition.sources ↔ v ∈ B.bipartition.sources := by
    obtain ⟨a,rfl⟩ := B.vertices.surjective v
    cases a with
    | none =>
      change vertexMap f B.parent ∈ D.bipartition.sources ↔ B.parent ∈ B.bipartition.sources
      rw [map_parent,D.parent_side,B.parent_side]
      rcases hr with ⟨h,k,_⟩|⟨h,k,_⟩
      · exact iff_of_false (fun hs => (D.sink_iff _).mp hs k) (fun hs => (B.sink_iff _).mp hs h)
      · exact iff_of_true k h
    | some a =>
      rcases a with i|j
      · change vertexMap f i.val ∈ D.bipartition.sources ↔ i.val ∈ B.bipartition.sources
        rw [map_source]
        exact iff_of_true (f.source i).property.1 i.property.1
      · change vertexMap f j.val ∈ D.bipartition.sources ↔ j.val ∈ B.bipartition.sources
        rw [map_sink]
        exact iff_of_false ((D.sink_iff _).mp (f.sink j).property.1) ((B.sink_iff _).mp j.property.1)
  refine ⟨⟨vertexMap f,edgeMap f,?_⟩,map_parent f,root,?_,src,?_⟩
  · intro e
    obtain ⟨a,rfl⟩ := B.allEdges.surjective e
    cases a with
    | none =>
      change D.graph.boundary (edgeMap f B.parentEdge) = Sym2.map (vertexMap f) (B.graph.boundary B.parentEdge)
      rw [map_parent_edge,B.endpoints,D.endpoints]
      exact congrArg₂ Sym2.mk (map_parent f).symm root.symm
    | some a =>
      change D.graph.boundary (edgeMap f (B.cellEdge a)) = Sym2.map (vertexMap f) (B.graph.boundary (B.cellEdge a))
      rw [map_cell,D.cell_boundary,B.cell_boundary]
      exact congrArg₂ Sym2.mk (map_source f a.val.1).symm (map_sink f a.val.2).symm
  · intro e
    obtain ⟨a,rfl⟩ := B.allEdges.surjective e
    cases a with
    | none =>
      change D.color (edgeMap f B.parentEdge) = B.color B.parentEdge
      rw [map_parent_edge]
      exact hd.symm
    | some a =>
      change D.color (edgeMap f (B.cellEdge a)) = B.color (B.cellEdge a)
      rw [map_cell,D.cell_color,B.cell_color]
      exact f.color _ _ a.property
  · intro v
    change vertexMap f v ∈ D.bipartition.sinks ↔ v ∈ B.bipartition.sinks
    rw [D.sink_iff,B.sink_iff,src]

end Extension

/-- Definition 7.44(5). The source count on a branch isomorphism class, excluding the adjoined
parent. -/
def classSourceCount {d : Fin 3} {side : Data → Prop} :
    Quotient (branchRelation d side) → ℕ :=
  Quotient.lift (fun B => sourceCount B.val) (by
    rintro B D ⟨e⟩
    exact e.sources)

abbrev SourceBranchesAt (n : ℕ) (d : Fin 3) :=
  {q : SourceBranches d // classSourceCount q = n}

abbrev SinkBranchesAt (n : ℕ) (d : Fin 3) :=
  {q : SinkBranches d // classSourceCount q = n}

private theorem card_out {d : Fin 3} {side : Data → Prop} {n : ℕ}
    (q : {q : Quotient (branchRelation d side) // classSourceCount q = n}) :
    Fintype.card q.val.out.val.Src = n := by
  have h : sourceCount q.val.out.val = classSourceCount q.val :=
    congrArg (classSourceCount (d:=d) (side:=side)) (Quotient.out_eq q.val)
  rw [← Nat.card_eq_fintype_card]
  exact h.trans q.property

private theorem same_class {d : Fin 3} {side : Data → Prop}
    {p q : Quotient (branchRelation d side)} (e : Iso p.out.val q.out.val) : p = q := by
  refine (Quotient.out_eq p).symm.trans (Eq.trans ?_ (Quotient.out_eq q))
  exact Quotient.sound ⟨e⟩

private def sourceTable {n : ℕ} {d : Fin 3} (p : SourceBranchesAt n d) :
    SourceObject p.val.out.val.Src p.val.out.val.Snk d :=
  ⟨(p.val.out.val.table,p.val.out.val.sourceRoot p.val.out.property.2),
    Eq.mp (congrArg (KroneckerLeafDeletedSourceBranch.IsSourceBranch p.val.out.val.table
      (p.val.out.val.sourceRoot p.val.out.property.2)) p.val.out.property.1)
      (p.val.out.val.sourceObject p.val.out.property.2).property⟩

private def sinkTable {n : ℕ} {d : Fin 3} (p : SinkBranchesAt n d) :
    SinkObject p.val.out.val.Src p.val.out.val.Snk d :=
  ⟨(p.val.out.val.table,p.val.out.val.sinkRoot p.val.out.property.2),
    Eq.mp (congrArg (KroneckerOutgoingSinkBranches.IsSinkBranch p.val.out.val.table
      (p.val.out.val.sinkRoot p.val.out.property.2)) p.val.out.property.1)
      (p.val.out.val.sinkObject p.val.out.property.2).property⟩

/-- Encode a source-rooted branch by its pointed table on n and 2n labels. -/
def sourceClassEmbedding (n : ℕ) (d : Fin 3) :
    SourceBranchesAt n d ↪ SourceDegreeClass n d where
  toFun p := sourceClassOf (sourceTable p) (card_out p)
  inj' := by
    intro p q h
    obtain ⟨f,hf⟩ := (source_class_of_eq_iff (sourceTable p) (sourceTable q)
      (card_out p) (card_out q)).mp h
    apply Subtype.ext
    apply same_class (p:=p.val) (q:=q.val)
    exact extendPointedIso (B:=p.val.out.val) (D:=q.val.out.val) f
      (p.val.out.property.1.trans q.val.out.property.1.symm)
      (.inl ⟨p.val.out.property.2,q.val.out.property.2,hf⟩)

/-- Encode a sink-rooted branch by its pointed table on n and 2n+1 labels. -/
def sinkClassEmbedding (n : ℕ) (d : Fin 3) :
    SinkBranchesAt n d ↪ SinkDegreeClass n d where
  toFun p := sinkClassOf (sinkTable p) (card_out p)
  inj' := by
    intro p q h
    obtain ⟨f,hf⟩ := (sink_class_of_eq_iff (sinkTable p) (sinkTable q)
      (card_out p) (card_out q)).mp h
    apply Subtype.ext
    apply same_class (p:=p.val) (q:=q.val)
    exact extendPointedIso (B:=p.val.out.val) (D:=q.val.out.val) f
      (p.val.out.property.1.trans q.val.out.property.1.symm)
      (.inr ⟨p.val.out.property.2,q.val.out.property.2,hf⟩)

/-- Lemma 7.45, Claim 1, source branches. -/
theorem source_branches_finite (n : ℕ) (d : Fin 3) :
    Finite {q : SourceBranches d // classSourceCount q = n} :=
  Finite.of_injective (sourceClassEmbedding n d) (sourceClassEmbedding n d).injective

/-- Lemma 7.45, Claim 1, sink branches. -/
theorem sink_branches_finite (n : ℕ) (d : Fin 3) :
    Finite {q : SinkBranches d // classSourceCount q = n} :=
  Finite.of_injective (sinkClassEmbedding n d) (sinkClassEmbedding n d).injective


namespace Completion
open KroneckerIncidencePresentation KroneckerBipartiteIncidence
open KroneckerColoredLeafExtension KroneckerLeafDeletedSourceBranch
open KroneckerColoredTableTranspose KroneckerBipartiteLeafExtension

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
variable {d : Fin 3}

private abbrev cells (E : ColoredTable A B) := Pair (Incidence E)

@[reducible] private def graphOf (E : ColoredTable A B) : Graph where
  Vert := A ⊕ B
  Edge := cells E
  boundary e := s(Sum.inl e.val.1, Sum.inr e.val.2)

private def partsOf (E : ColoredTable A B) : (graphOf E).Bipartition where
  sources := Set.range Sum.inl
  sinks := Set.range Sum.inr
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨_,rfl⟩ ⟨_,h⟩; cases h)
  exhaustive := Set.eq_univ_of_forall (by
    rintro (i|j)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨j,rfl⟩)
  endpoints e := ⟨_,⟨e.val.1,rfl⟩,_,⟨e.val.2,rfl⟩,rfl⟩

private def paint (E : ColoredTable A B) (e : cells E) : Fin 3 :=
  (coloring E).color e.val.1 e.val.2 e.property

omit [Fintype A] [Fintype B] in
private theorem proper (E : ColoredTable A B) (v : A ⊕ B) (e f : cells E)
    (he : v ∈ (graphOf E).boundary e) (hf : v ∈ (graphOf E).boundary f)
    (hc : paint E e = paint E f) : e = f := by
  rcases e with ⟨⟨i,j⟩,h⟩
  rcases f with ⟨⟨k,l⟩,g⟩
  have a := code_color E i j h
  have b := code_color E k l g
  change (coloring E).color i j h = (coloring E).color k l g at hc
  rw [hc] at a
  cases v with
  | inl u =>
    simp [graphOf] at he hf
    subst i
    subst k
    exact Subtype.ext (Prod.ext rfl (E.atSource _ _ _ _ a b))
  | inr w =>
    simp [graphOf] at he hf
    subst j
    subst l
    exact Subtype.ext (Prod.ext (E.atSink _ _ _ _ a b) rfl)

omit [Fintype A] in
private theorem incident_card (E : ColoredTable A B) (i : A) :
    Nat.card {e : cells E // Sum.inl i ∈ (graphOf E).boundary e} =
      Fintype.card {j // Incidence E i j} := by
  let f : {j // Incidence E i j} → {e : cells E // Sum.inl i ∈ (graphOf E).boundary e} :=
    fun j => ⟨⟨(i,j.val),j.property⟩,by simp [graphOf]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j k h
      exact Subtype.ext (congrArg (fun e => e.val.val.2) h)
    · rintro ⟨⟨⟨a,b⟩,h⟩,ha⟩
      simp [graphOf] at ha
      subst a
      exact ⟨⟨b,h⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans Nat.card_eq_fintype_card

/-- Add the parent before taking the isomorphism class. -/
private structure Extension (T : ColoredTable I J) (d : Fin 3) (A B : Type) where
  full : ColoredTable A B
  tree : (incidenceGraph (Incidence full)).IsTree
  parent : A ⊕ B
  root : A ⊕ B
  p : A
  q : B
  color : full.code p q = some d
  ends : s((Sum.inl p : A ⊕ B),Sum.inr q) = s(parent,root)
  leaf : ∀ a b, Incidence full a b → parent ∈ s((Sum.inl a : A ⊕ B),Sum.inr b) → a = p ∧ b = q
  saturated : ∀ a, Sum.inl a ≠ parent → Nat.card {b // Incidence full a b} = 3
  left : I → A
  right : J → B
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  left_range : ∀ a, (∃ i, left i = a) ↔ Sum.inl a ≠ parent
  right_range : ∀ b, (∃ j, right j = b) ↔ Sum.inr b ≠ parent
  restrict : ∀ i j, full.code (left i) (right j) = T.code i j

namespace Extension
variable {T : ColoredTable I J} (X : Extension T d A B)

private def data : Data where
  graph := graphOf X.full
  finiteVert := inferInstanceAs (Finite (A ⊕ B))
  finiteEdge := inferInstanceAs (Finite (cells X.full))
  tree := Presentation.tree (G:=graphOf X.full) (R:=Incidence X.full)
    ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl⟩ X.tree
  bipartition := partsOf X.full
  color := paint X.full
  proper := proper X.full
  parent := X.parent
  root := X.root
  parentEdge := ⟨(X.p,X.q),d,X.color⟩
  endpoints := X.ends
  parent_leaf e h := Subtype.ext (Prod.ext (X.leaf _ _ e.property h).1 (X.leaf _ _ e.property h).2)
  source_degree := by
    rintro _ ⟨a,rfl⟩ ha
    exact (incident_card X.full a).trans (Nat.card_eq_fintype_card.symm.trans (X.saturated a ha))

omit [Fintype I] [Fintype J] in
private theorem parent_color : parentColor X.data = d :=
  Option.some.inj ((code_color X.full X.p X.q ⟨d,X.color⟩).symm.trans X.color)

private def leftEquiv : I ≃ X.data.Src := by
  let f : I → X.data.Src := fun i =>
    ⟨.inl (X.left i),⟨_,rfl⟩,(X.left_range _).mp ⟨i,rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => X.left_inj (Sum.inl.inj (congrArg Subtype.val h)),?_⟩
  rintro ⟨_,⟨a,rfl⟩,ha⟩
  obtain ⟨i,rfl⟩ := (X.left_range a).mpr ha
  exact ⟨i,rfl⟩

private def rightEquiv : J ≃ X.data.Snk := by
  let f : J → X.data.Snk := fun j =>
    ⟨.inr (X.right j),⟨_,rfl⟩,(X.right_range _).mp ⟨j,rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => X.right_inj (Sum.inr.inj (congrArg Subtype.val h)),?_⟩
  rintro ⟨_,⟨b,rfl⟩,hb⟩
  obtain ⟨j,rfl⟩ := (X.right_range b).mpr hb
  exact ⟨j,rfl⟩

omit [Fintype I] [Fintype J] in
private theorem restored_code (i : I) (j : J) (c : Fin 3) :
    X.data.table.code (X.leftEquiv i) (X.rightEquiv j) = some c ↔ T.code i j = some c := by
  rw [Data.table_code,← X.restrict]
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩,he,hc⟩
    change s((Sum.inl a : A ⊕ B),Sum.inr b) = s((Sum.inl (X.left i) : A ⊕ B),Sum.inr (X.right j)) at he
    rcases Sym2.eq_iff.mp he with he|he
    · obtain rfl := Sum.inl.inj he.1
      obtain rfl := Sum.inr.inj he.2
      exact (code_color X.full _ _ h).trans (congrArg some hc)
    · cases he.1
  · intro hc
    exact ⟨⟨(X.left i,X.right j),c,hc⟩,rfl,
      Option.some.inj ((code_color X.full _ _ ⟨c,hc⟩).symm.trans hc)⟩

private def restore : ColoredIso (coloring T) (coloring X.data.table) where
  source := X.leftEquiv
  sink := X.rightEquiv
  incidence i j := exists_congr (X.restored_code i j)
  color i j h := Option.some.inj ((code_color X.data.table _ _ _).symm.trans
    ((X.restored_code i j _).mpr (code_color T i j h)))

end Extension

private def fromSource (T : ColoredTable I J) (r : I)
    (h : IsSourceBranch T r d) : Extension T d I (Option J) where
  full := extendColoredTable T r d (source_branch_parent_color_absent h)
  tree := extended_colored_tree T r d h
  parent := .inr none
  root := .inl r
  p := r
  q := none
  color := by simp [extendColoredTable]
  ends := Sym2.eq_swap
  leaf := by
    intro i j hi hj
    simp at hj
    subst j
    exact ⟨(extended_colored_incidence T r d (source_branch_parent_color_absent h) i none).mp hi,rfl⟩
  saturated i _ := Nat.card_eq_fintype_card.trans
    (KroneckerSourceBranchCompletion.completed_source_degrees T r d h i)
  left := id
  right := some
  left_inj := Function.injective_id
  right_inj := fun _ _ h => Option.some.inj h
  left_range := by intro a; simp
  right_range := by intro b; cases b <;> simp
  restrict _ _ := rfl

private def fromSink (T : ColoredTable I J) (r : J)
    (h : KroneckerOutgoingSinkBranches.IsSinkBranch T r d) :
    Extension T d (Option I) J where
  full := transposeTable (extendColoredTable (transposeTable T) r d h.2.2)
  tree := by
    apply (transpose_tree_iff _).mpr
    rw [extended_colored_graph]
    exact leaf_extension_tree _ _ ((transpose_tree_iff T).mpr h.1)
  parent := .inl none
  root := .inr r
  p := none
  q := r
  color := by simp [transposeTable,extendColoredTable]
  ends := rfl
  leaf := by
    intro i j hi hj
    simp at hj
    subst i
    exact ⟨rfl,(extended_colored_incidence (transposeTable T) r d h.2.2 j none).mp hi⟩
  saturated := by
    rintro (_|i) hi
    · exact False.elim (hi rfl)
    · change Nat.card {j // Incidence T i j} = 3
      exact Nat.card_eq_fintype_card.trans (KroneckerSinkBranchSizes.sink_branch_source_degrees h i)
  left := some
  right := id
  left_inj := fun _ _ h => Option.some.inj h
  right_inj := Function.injective_id
  left_range := by intro a; cases a <;> simp
  right_range := by intro b; simp
  restrict _ _ := rfl

/-- Restore the extra parent of a source branch, retaining its prescribed color. -/
theorem source_surjective (n : ℕ) (d : Fin 3) : Function.Surjective (sourceClassEmbedding n d) := by
  intro q
  obtain ⟨S,rfl⟩ := Quotient.mk''_surjective q
  let X := fromSource S.val.1 S.val.2 S.property
  have hroot : IsSource X.data := ⟨S.val.2,rfl⟩
  let B : {B : Data // parentColor B = d ∧ IsSource B} := ⟨X.data,X.parent_color,hroot⟩
  let p : SourceBranchesAt n d :=
    ⟨Quotient.mk (branchRelation d IsSource) B,
      (Nat.card_congr X.leftEquiv).symm.trans (Nat.card_fin n)⟩
  refine ⟨p,?_⟩
  have hout : Quotient.mk (branchRelation d IsSource) p.val.out =
      Quotient.mk (branchRelation d IsSource) B := Quotient.out_eq p.val
  obtain ⟨e⟩ := Quotient.exact hout
  change sourceClassOf (sourceTable p) (card_out p) = _
  rw [← source_class_of_canonical S]
  apply (source_class_of_eq_iff _ _ _ _).mpr
  refine ⟨e.tableIso.trans X.restore.symm,?_⟩
  change X.restore.source.symm (e.tableIso.source
    (p.val.out.val.sourceRoot p.val.out.property.2)) = S.val.2
  rw [e.table_roots.1 p.val.out.property.2 hroot]
  exact X.restore.source.symm_apply_apply S.val.2

/-- Restore the extra parent of a sink branch, retaining its prescribed color. -/
theorem sink_surjective (n : ℕ) (d : Fin 3) : Function.Surjective (sinkClassEmbedding n d) := by
  intro q
  obtain ⟨S,rfl⟩ := Quotient.mk''_surjective q
  let X := fromSink S.val.1 S.val.2 S.property
  have hroot : IsSink X.data := ⟨S.val.2,rfl⟩
  let B : {B : Data // parentColor B = d ∧ IsSink B} := ⟨X.data,X.parent_color,hroot⟩
  let p : SinkBranchesAt n d :=
    ⟨Quotient.mk (branchRelation d IsSink) B,
      (Nat.card_congr X.leftEquiv).symm.trans (Nat.card_fin n)⟩
  refine ⟨p,?_⟩
  have hout : Quotient.mk (branchRelation d IsSink) p.val.out =
      Quotient.mk (branchRelation d IsSink) B := Quotient.out_eq p.val
  obtain ⟨e⟩ := Quotient.exact hout
  change sinkClassOf (sinkTable p) (card_out p) = _
  rw [← sink_class_of_canonical S]
  apply (sink_class_of_eq_iff _ _ _ _).mpr
  refine ⟨e.tableIso.trans X.restore.symm,?_⟩
  change X.restore.sink.symm (e.tableIso.sink
    (p.val.out.val.sinkRoot p.val.out.property.2)) = S.val.2
  rw [e.table_roots.2 p.val.out.property.2 hroot]
  exact X.restore.sink.symm_apply_apply S.val.2

end Completion

open KroneckerBranchClassWeights KroneckerBranchWeights
variable {R : Type*} [CommSemiring R] (x : R) (y : Fin 3 → R)

/-- Definition 7.46(1). Label source-rooted branches with n sources and parent color d. -/
def sourceBranchEquiv (n : ℕ) (d : Fin 3) : SourceBranchesAt n d ≃ SourceDegreeClass n d :=
  Equiv.ofBijective (sourceClassEmbedding n d)
    ⟨(sourceClassEmbedding n d).injective, Completion.source_surjective n d⟩

theorem sourceBranchEquiv_weight {n : ℕ} {d : Fin 3} (p : SourceBranchesAt n d) :
    sourceClassWeight x y (sourceBranchEquiv n d p) =
      branchClassWeight x y d IsSource p.val := by
  change sourceClassWeight x y (sourceClassOf (sourceTable p) (card_out p)) = _
  rw [canonical_source_weight]
  have hw : BranchWeight x y p.val.out.val = branchClassWeight x y d IsSource p.val :=
    congrArg (branchClassWeight x y d IsSource) (Quotient.out_eq p.val)
  exact (p.val.out.val.source_weight x y p.val.out.property.2).symm.trans hw

/-- Definition 7.46(2). Label sink-rooted branches, excluding the adjoined parent from n. -/
def sinkBranchEquiv (n : ℕ) (d : Fin 3) : SinkBranchesAt n d ≃ SinkDegreeClass n d :=
  Equiv.ofBijective (sinkClassEmbedding n d)
    ⟨(sinkClassEmbedding n d).injective, Completion.sink_surjective n d⟩

theorem sinkBranchEquiv_weight {n : ℕ} {d : Fin 3} (p : SinkBranchesAt n d) :
    sinkClassWeight x y (sinkBranchEquiv n d p) =
      branchClassWeight x y d IsSink p.val := by
  change sinkClassWeight x y (sinkClassOf (sinkTable p) (card_out p)) = _
  rw [canonical_sink_weight]
  have hw : BranchWeight x y p.val.out.val = branchClassWeight x y d IsSink p.val :=
    congrArg (branchClassWeight x y d IsSink) (Quotient.out_eq p.val)
  have h := p.val.out.val.sink_weight x y p.val.out.property.2
  have he := congrArg (fun c => sinkWeight p.val.out.val.table
    (p.val.out.val.sinkRoot p.val.out.property.2) c x y) p.val.out.property.1
  exact he.symm.trans (h.symm.trans hw)

end KroneckerManuscriptQuiverDefinitions.ColoredBranch

namespace KroneckerMarkedRepresentationClasses
open KroneckerFiniteColoredTables KroneckerColoredIncidenceIso
open KroneckerSaturatedTableAction KroneckerMarkedCarrierTransport KroneckerColoredTableTransport
open KroneckerLabelledTreeClassCount KroneckerTableLeafMarks KroneckerBranchWeights

abbrev FixedTrees (n : ℕ) := TreeClass (Fin n) (Fin (2*n+1))

/-- Forget both labellings. The quotient by the two permutation groups
already identifies exactly the color-preserving bipartite isomorphisms. -/
def treeClassEquiv (n : ℕ) : FixedTrees n ≃ TreeIsomClass n := by
  let F : SaturatedTable (Fin n) (Fin (2*n+1)) → TreeAt n :=
    fun M => ⟨tableTree M,Fintype.card_fin n⟩
  have criterion (M N : SaturatedTable (Fin n) (Fin (2*n+1))) :
      (Quotient.mk'' M : FixedTrees n) = Quotient.mk'' N ↔ treeRelation n (F M) (F N) :=
    class_eq_iff _ _ M N
  let f : FixedTrees n → TreeIsomClass n :=
    Quotient.map F (fun M N h => (criterion M N).mp (Quotient.sound h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro q r
    obtain ⟨M,rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨N,rfl⟩ := Quotient.mk''_surjective r
    intro h
    apply (criterion M N).mpr
    change Quotient.mk (treeRelation n) (F M) = Quotient.mk _ (F N) at h
    exact Quotient.exact h
  · intro q
    induction q using Quotient.inductionOn with
    | _ A =>
      let T := A.val
      let C := T.incidenceColors
      let B : SaturatedTable T.Source T.Sink := ⟨ofColoring C,
        (ofColoringIso C).graphIso.isTree_iff.mp T.tree, fun i =>
          ((ofColoringIso C).source_degree i).trans (T.three_neighbors i)⟩
      have hs : Fintype.card T.Source = n := A.property
      have ht := KroneckerSaturatedTreeDimensions.saturated_tree_sink_count
        T.incidence T.tree T.three_neighbors
      rw [hs] at ht
      let s := Fintype.equivFinOfCardEq hs
      let t := Fintype.equivFinOfCardEq ht
      refine ⟨Quotient.mk'' (transportSaturated B s t),Eq.symm ?_⟩
      change Quotient.mk (treeRelation n) A = Quotient.mk _ (F (transportSaturated B s t))
      exact Quotient.sound ⟨(ofColoringIso C).trans (transportIso B.val s t)⟩

theorem treeClassEquiv_weight {R : Type*} [CommSemiring R] (x : R) (y : Fin 3 → R)
    {n : ℕ} (q : FixedTrees n) :
    treeClassWeight x y n (treeClassEquiv n q) = sourceWeight q.out.val x y := by
  have h : treeClassWeight x y n (treeClassEquiv n (Quotient.mk'' q.out)) =
      sourceWeight q.out.val x y :=
    source_weight_iso (ofColoringIso (tableTree q.out).incidenceColors).symm x y
  exact (congrArg (fun r => treeClassWeight x y n (treeClassEquiv n r))
    (Quotient.out_eq q)).symm.trans h

/-- Definition 7.44(7). The number of sink leaves of each color on a tree isomorphism class. -/
def leafCounts (n : ℕ) : TreeIsomClass n → Fin 3 → ℕ :=
  Quotient.lift (fun A d => Fintype.card {j // LeafMark (ofColoring A.val.incidenceColors) d j})
    (by
      rintro A B ⟨e⟩
      funext d
      exact leaf_mark_count_invariant (((ofColoringIso A.val.incidenceColors).symm.trans e).trans
        (ofColoringIso B.val.incidenceColors)) d)

theorem treeClassEquiv_leaves {n : ℕ} (q : FixedTrees n) :
    leafCounts n (treeClassEquiv n q) =
      KroneckerTreeLeafEnumerator.leafProfile (Fin n) (Fin (2*n+1)) q := by
  refine (congrArg (fun r => leafCounts n (treeClassEquiv n r)) (Quotient.out_eq q)).symm.trans ?_
  funext d
  exact leaf_mark_count_invariant (ofColoringIso (tableTree q.out).incidenceColors).symm d

end KroneckerMarkedRepresentationClasses

