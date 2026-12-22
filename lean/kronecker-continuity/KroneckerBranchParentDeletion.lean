import KroneckerCanonicalBranchClasses
import KroneckerBranchWeightTransport
import KroneckerLeafDeletedSourceBranch
import KroneckerFiniteBranchClasses

/-!
# Deletion of the parent of a branch

Manuscript references include Definition 7.44, Lemma 7.45.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open KroneckerManuscriptQuiverDefinitions
attribute [local instance] Classical.propDecidable Classical.decEq
namespace KroneckerManuscriptQuiverDefinitions.ColoredBranch
open KroneckerFiniteColoredTables KroneckerBipartiteIncidence KroneckerProperColoredReflection
open KroneckerTableLeafMarks KroneckerSinkBranchLeafProfile KroneckerBranchWeights
open KroneckerLeafDeletedSourceBranch KroneckerOutgoingSinkBranches
open SimpleGraph
namespace Data
variable (B : Data)

abbrev Src := {v : B.graph.Vert // v ∈ B.bipartition.sources ∧ v ≠ B.parent}
abbrev Snk := {v : B.graph.Vert // v ∈ B.bipartition.sinks ∧ v ≠ B.parent}
noncomputable instance srcFin : Fintype B.Src := Fintype.ofFinite _
noncomputable instance snkFin : Fintype B.Snk := Fintype.ofFinite _

private theorem no_loop : B.root ≠ B.parent := by
  intro h
  exact B.tree.choose.1 B.parentEdge B.parent (by rw [B.endpoints,h])

def sourceRoot (h : IsSource B) : B.Src := ⟨B.root,h,B.no_loop⟩
def sinkRoot (h : IsSink B) : B.Snk := ⟨B.root,h,B.no_loop⟩
abbrev adjacent (i : B.Src) (j : B.Snk) := ∃ e, B.graph.boundary e = s(i.val,j.val)

private theorem edges (i : B.Src) (j : B.Snk) (h : B.adjacent i j) :
    i.val ∈ B.graph.boundary h.choose ∧ j.val ∈ B.graph.boundary h.choose := by
  rw [h.choose_spec]
  simp

def edgeColors : ProperColoring B.adjacent where
  color _ _ h := B.color h.choose
  at_source := by
    intro i j k he
    have h := B.proper i.val _ _ (B.edges i j.val j.property).1 (B.edges i k.val k.property).1 he
    have hb := j.property.choose_spec
    rw [h,k.property.choose_spec] at hb
    apply Subtype.ext
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hb with h'|h'
    · exact h'.2.symm
    · exact h'.1.symm.trans h'.2.symm
  at_sink := by
    intro j i k he
    have h := B.proper j.val _ _ (B.edges i.val j i.property).2 (B.edges k.val j k.property).2 he
    have hb := i.property.choose_spec
    rw [h,k.property.choose_spec] at hb
    apply Subtype.ext
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hb with h'|h'
    · exact h'.1.symm
    · exact h'.2.symm.trans h'.1.symm

def table : ColoredTable B.Src B.Snk := ofColoring B.edgeColors

theorem table_code (i : B.Src) (j : B.Snk) (d : Fin 3) :
    B.table.code i j = some d ↔ ∃ e, B.graph.boundary e = s(i.val,j.val) ∧ B.color e = d := by
  change (if h : B.adjacent i j then some (B.color h.choose) else none) = some d ↔ _
  split
  · rename_i h
    constructor
    · exact fun hd => ⟨_,h.choose_spec,Option.some.inj hd⟩
    · rintro ⟨e,he,rfl⟩
      rw [B.tree.choose.2 (h.choose_spec.trans he.symm)]
  · rename_i h
    exact ⟨fun hn => (by cases hn),fun ⟨e,he,_⟩ => False.elim (h ⟨e,he⟩)⟩

theorem table_adj (i : B.Src) (j : B.Snk) : Incidence B.table i j ↔ B.adjacent i j :=
  of_coloring_incidence B.edgeColors i j

private theorem oriented (i j : B.graph.Vert) (hi : i ∈ B.bipartition.sources)
    (_hj : j ∈ B.bipartition.sinks) {u v : B.graph.Vert} (_hu : u ∈ B.bipartition.sources)
    (hv : v ∈ B.bipartition.sinks) (he : s(i,j) = s(u,v)) : i = u ∧ j = v := by
  rcases Sym2.eq_iff.mp he with h|h
  · exact h
  · exact False.elim (Set.disjoint_left.mp B.bipartition.disjoint hi (h.1.symm ▸ hv))

private theorem at_sink (j : B.Snk) (e : B.graph.Edge) (he : j.val ∈ B.graph.boundary e) :
    (∃ i : B.Src, B.graph.boundary e = s(i.val,j.val)) ∨
      (e = B.parentEdge ∧ j.val = B.root) := by
  obtain ⟨u,hu,v,hv,h⟩ := B.bipartition.endpoints e
  rw [h] at he
  have hv' : j.val = v := by
    have hor : j.val = u ∨ j.val = v := by simpa using he
    exact hor.resolve_left (fun hj => Set.disjoint_left.mp B.bipartition.disjoint
      (hj.symm ▸ hu) j.property.1)
  by_cases hp : u = B.parent
  · have he' := B.parent_leaf e (by rw [h,hp]; simp)
    have ht := h.symm.trans (he'.symm ▸ B.endpoints : B.graph.boundary e = s(B.parent,B.root))
    rw [hp] at ht
    refine .inr ⟨he',hv'.trans ?_⟩
    rcases Sym2.eq_iff.mp ht with a|a
    · exact a.2
    · exact a.2.trans a.1
  · exact .inl ⟨⟨u,hu,hp⟩,by change _ = s(u,j.val); rw [hv',h]⟩

private def leaf (j : B.Snk) (d : Fin 3) : Prop :=
  ∃ e, j.val ∈ B.graph.boundary e ∧ B.color e = d ∧
    ∀ a, j.val ∈ B.graph.boundary a → a = e

private theorem leaf_off_root (j : B.Snk) (hj : j.val ≠ B.root) (d : Fin 3) :
    B.leaf j d ↔ LeafMark B.table d j := by
  constructor
  · rintro ⟨e,he,hc,hu⟩
    obtain ⟨i,hi⟩ := (B.at_sink j e he).resolve_right (fun h => hj h.2)
    have ha := (B.table_code i j d).mpr ⟨e,hi,hc⟩
    refine ⟨Fintype.card_eq_one_iff.mpr ⟨⟨i,d,ha⟩,?_⟩,i,ha⟩
    rintro ⟨k,hk⟩
    obtain ⟨a,h⟩ := (B.table_adj k j).mp hk
    rw [hu a (by rw [h]; simp)] at h
    exact Subtype.ext (Subtype.ext (B.oriented _ _ k.property.1 j.property.1
      i.property.1 j.property.1 (h.symm.trans hi)).1)
  · rintro ⟨h,i,hi⟩
    obtain ⟨e,he,hc⟩ := (B.table_code i j d).mp hi
    refine ⟨e,by rw [he]; simp,hc,?_⟩
    intro a ha
    obtain ⟨k,hk⟩ := (B.at_sink j a ha).resolve_right (fun h => hj h.2)
    obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp h
    have heq : k = i := congrArg Subtype.val ((hz ⟨k,(B.table_adj k j).mpr ⟨a,hk⟩⟩).trans
      (hz ⟨i,d,hi⟩).symm)
    subst k
    exact B.tree.choose.2 (hk.trans he.symm)

private theorem leaf_at_root (hr : IsSink B) (d : Fin 3) :
    B.leaf (B.sinkRoot hr) d ↔ (∀ i, ¬ Incidence B.table i (B.sinkRoot hr)) ∧ d = parentColor B := by
  have hp : B.root ∈ B.graph.boundary B.parentEdge := by rw [B.endpoints]; simp
  constructor
  · rintro ⟨e,_,hc,hu⟩
    have he := hu B.parentEdge hp
    refine ⟨?_,hc.symm.trans (congrArg B.color he.symm)⟩
    intro i hi
    obtain ⟨a,ha⟩ := (B.table_adj _ _).mp hi
    have h := hu a (by rw [ha]; simp)
    rw [h,← he,B.endpoints] at ha
    change s(B.parent,B.root) = s(i.val,B.root) at ha
    rcases Sym2.eq_iff.mp ha with h'|h'
    · exact i.property.2 h'.1.symm
    · exact B.no_loop h'.1.symm
  · rintro ⟨hn,rfl⟩
    refine ⟨_,hp,rfl,fun a ha => ?_⟩
    rcases B.at_sink _ _ ha with ⟨i,hi⟩|h
    · exact False.elim (hn i ((B.table_adj _ _).mpr ⟨a,hi⟩))
    · exact h.1

private theorem count_leaves (d : Fin 3) (P : B.Snk → Prop) [DecidablePred P]
    (h : ∀ j, B.leaf j d ↔ P j) :
    leafCount B d = Fintype.card {j // P j} := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact ⟨fun v => ⟨⟨v.val,v.property.1,v.property.2.1⟩,(h _).mp v.property.2.2⟩,
    fun j => ⟨j.val.val,j.val.property.1,j.val.property.2,(h _).mpr j.property⟩,
    fun _ => rfl,fun _ => rfl⟩

variable {R : Type*} [CommSemiring R] (x : R) (y : Fin 3 → R)

theorem source_weight (hr : IsSource B) : BranchWeight x y B = sourceWeight B.table x y := by
  have hs : sourceCount B = Fintype.card B.Src := Nat.card_eq_fintype_card
  have hl (d : Fin 3) : leafCount B d = Fintype.card {j // LeafMark B.table d j} :=
    B.count_leaves d _ (fun j => B.leaf_off_root j (fun he =>
      Set.disjoint_left.mp B.bipartition.disjoint hr (he ▸ j.property.1)) d)
  unfold BranchWeight sourceWeight
  rw [hs,funext hl]

theorem sink_weight (hr : IsSink B) :
    BranchWeight x y B = sinkWeight B.table (B.sinkRoot hr) (parentColor B) x y := by
  have hs : sourceCount B = Fintype.card B.Src := Nat.card_eq_fintype_card
  have hl (d : Fin 3) : leafCount B d =
      Fintype.card {j // SinkLeaf B.table (B.sinkRoot hr) (parentColor B) d j} := by
    apply B.count_leaves
    intro j
    by_cases h : j = B.sinkRoot hr
    · subst j
      rw [sink_leaf_root]
      exact B.leaf_at_root hr d
    · simpa only [SinkLeaf,ne_eq,h,not_false_eq_true,true_and,false_and,or_false] using
        B.leaf_off_root j (fun he => h (Subtype.ext he)) d
  unfold BranchWeight sinkWeight
  rw [hs,funext hl]

def parentDeletedSides : (B.Src ⊕ B.Snk) ≃ {v : B.graph.Vert // v ≠ B.parent} := by
  let f : B.Src ⊕ B.Snk → {v : B.graph.Vert // v ≠ B.parent} :=
    Sum.elim (fun i => ⟨i.val,i.property.2⟩) (fun j => ⟨j.val,j.property.2⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (i|j) (k|l) h
    · have he : i.val = k.val := congrArg (fun v : {v : B.graph.Vert // v ≠ B.parent} => v.val) h
      exact congrArg Sum.inl (Subtype.ext he)
    · have he : i.val = l.val := congrArg Subtype.val h
      exact False.elim (Set.disjoint_left.mp B.bipartition.disjoint i.property.1
        (he.symm ▸ l.property.1))
    · have he : j.val = k.val := congrArg Subtype.val h
      exact False.elim (Set.disjoint_left.mp B.bipartition.disjoint k.property.1
        (he ▸ j.property.1))
    · have he : j.val = l.val := congrArg (fun v : {v : B.graph.Vert // v ≠ B.parent} => v.val) h
      exact congrArg Sum.inr (Subtype.ext he)
  · intro v
    have hv : v.val ∈ B.bipartition.sources ∪ B.bipartition.sinks :=
      B.bipartition.exhaustive.symm ▸ Set.mem_univ _
    rcases hv with h|h
    · exact ⟨.inl ⟨v.val,h,v.property⟩,rfl⟩
    · exact ⟨.inr ⟨v.val,h,v.property⟩,rfl⟩

private def prunedIso : incidenceGraph B.adjacent ≃g
    (B.graph.simpleGraph B.tree.choose).induce {v | v ≠ B.parent} where
  toEquiv := B.parentDeletedSides
  map_rel_iff' := by
    rintro (i|j) (k|l)
    · refine iff_false_intro ?_
      change ¬ ∃ e, B.graph.boundary e = s(i.val,k.val)
      rintro ⟨e,h⟩
      obtain ⟨u,_,v,hv,he⟩ := B.bipartition.endpoints e
      rcases Sym2.eq_iff.mp (h.symm.trans he) with he'|he'
      · exact Set.disjoint_left.mp B.bipartition.disjoint k.property.1 (he'.2.symm ▸ hv)
      · exact Set.disjoint_left.mp B.bipartition.disjoint i.property.1 (he'.1.symm ▸ hv)
    · rfl
    · exact (show (B.graph.simpleGraph B.tree.choose).Adj j.val k.val ↔
        (B.graph.simpleGraph B.tree.choose).Adj k.val j.val from
        ⟨fun h => h.symm,fun h => h.symm⟩)
    · refine iff_false_intro ?_
      change ¬ ∃ e, B.graph.boundary e = s(j.val,l.val)
      rintro ⟨e,h⟩
      obtain ⟨u,hu,v,_,he⟩ := B.bipartition.endpoints e
      rcases Sym2.eq_iff.mp (h.symm.trans he) with he'|he'
      · exact Set.disjoint_left.mp B.bipartition.disjoint (he'.1.symm ▸ hu) j.property.1
      · exact Set.disjoint_left.mp B.bipartition.disjoint (he'.2.symm ▸ hu) l.property.1

theorem table_tree : (incidenceGraph (Incidence B.table)).IsTree := by
  apply (ofColoringIso B.edgeColors).graphIso.isTree_iff.mp
  apply B.prunedIso.isTree_iff.mpr
  apply KroneckerSingleLeafPruning.prune_single_leaf_is_tree B.tree.choose_spec (r:=B.root)
  intro v
  constructor
  · rintro ⟨e,he⟩
    have h := B.parent_leaf e (by rw [he]; simp)
    rw [h,B.endpoints] at he
    rcases Sym2.eq_iff.mp he with he'|he'
    · exact he'.2.symm
    · exact False.elim (B.no_loop he'.2)
  · rintro rfl
    exact ⟨_,B.endpoints⟩

private theorem color_at (i : B.Src) (d : Fin 3) :
    (∃ j,B.table.code i j = some d) ↔ i.val ≠ B.root ∨ d ≠ parentColor B := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨e,he,hc⟩ := (B.table_code _ _ _).mp hj
    by_contra! h
    have ha := B.proper i.val e B.parentEdge (by rw [he]; simp)
      (by rw [h.1,B.endpoints]; simp) (hc.trans h.2)
    rw [ha,B.endpoints,h.1] at he
    rcases Sym2.eq_iff.mp he with he'|he'
    · exact B.no_loop he'.1.symm
    · exact j.property.2 he'.1.symm
  · intro h
    let A := {e : B.graph.Edge // i.val ∈ B.graph.boundary e}
    let : Fintype A := Fintype.ofFinite _
    let c : A → Fin 3 := fun e => B.color e.val
    have hc : Function.Bijective c := by
      apply (Fintype.bijective_iff_injective_and_card c).mpr
      refine ⟨fun a b he => Subtype.ext (B.proper _ _ _ a.property b.property he),?_⟩
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
      exact B.source_degree _ i.property.1 i.property.2
    obtain ⟨⟨e,he⟩,hd⟩ := hc.2 d
    change B.color e = d at hd
    obtain ⟨u,hu,v,hv,ha⟩ := B.bipartition.endpoints e
    have hi : i.val = u := by
      have h' : i.val = u ∨ i.val = v := by rw [ha] at he; simpa using he
      exact h'.resolve_right (fun heq => Set.disjoint_left.mp B.bipartition.disjoint
        i.property.1 (heq.symm ▸ hv))
    subst u
    have hp : v ≠ B.parent := by
      intro hp
      have hep := B.parent_leaf e (by rw [ha,hp]; simp)
      have hroot : i.val = B.root := by
        rw [hep,B.endpoints,hp] at ha
        rcases Sym2.eq_iff.mp ha with h'|h'
        · exact False.elim (B.no_loop h'.2)
        · exact h'.2.symm
      exact (h.resolve_left (not_not.mpr hroot)) (hd.symm.trans (congrArg B.color hep))
    exact ⟨⟨v,hv,hp⟩,(B.table_code _ _ _).mpr ⟨e,ha,hd⟩⟩

open KroneckerFiniteBranchObjects KroneckerCanonicalBranchClasses KroneckerBranchClassWeights

def sourceObject (hr : IsSource B) : SourceObject B.Src B.Snk (parentColor B) :=
  ⟨(B.table,B.sourceRoot hr),B.table_tree,by
    intro i d
    change (∃ j,B.table.code i j = some d) ↔ i ≠ B.sourceRoot hr ∨ d ≠ parentColor B
    rw [ne_eq,Subtype.ext_iff]
    exact B.color_at i d⟩

def sinkObject (hr : IsSink B) : SinkObject B.Src B.Snk (parentColor B) :=
  ⟨(B.table,B.sinkRoot hr),B.table_tree,fun i d =>
    (B.color_at i d).mpr (.inl (fun h => Set.disjoint_left.mp B.bipartition.disjoint
      i.property.1 (h.symm ▸ hr))),by
    intro i hi
    obtain ⟨e,he,hc⟩ := (B.table_code i (B.sinkRoot hr) (parentColor B)).mp hi
    change B.graph.boundary e = s(i.val,B.root) at he
    have he' := B.proper B.root e B.parentEdge (by rw [he]; simp) (by rw [B.endpoints]; simp) hc
    rw [he',B.endpoints] at he
    rcases Sym2.eq_iff.mp he with h|h
    · exact i.property.2 h.1.symm
    · exact B.no_loop h.1.symm⟩

theorem source_class_weight (hr : IsSource B) :
    sourceClassWeight x y (sourceClassOf (B.sourceObject hr)
      (show Fintype.card B.Src = sourceCount B from Nat.card_eq_fintype_card.symm)) =
        BranchWeight x y B :=
  (canonical_source_weight _ _ x y).trans (B.source_weight x y hr).symm

theorem sink_class_weight (hr : IsSink B) :
    sinkClassWeight x y (sinkClassOf (B.sinkObject hr)
      (show Fintype.card B.Src = sourceCount B from Nat.card_eq_fintype_card.symm)) =
        BranchWeight x y B :=
  (canonical_sink_weight _ _ x y).trans (B.sink_weight x y hr).symm

end Data
end KroneckerManuscriptQuiverDefinitions.ColoredBranch

namespace KroneckerManuscriptQuiverDefinitions.ColoredBranch
open KroneckerFiniteColoredTables KroneckerColoredIncidenceIso
variable {B D : Data} (f : Iso B D)


def Iso.srcEquiv (f : Iso B D) : B.Src ≃ D.Src := f.graphIso.vertexEquiv.subtypeEquiv (by
  intro v
  rw [f.source_iff,← f.parent_eq,f.graphIso.vertexEquiv.injective.ne_iff])

def Iso.snkEquiv (f : Iso B D) : B.Snk ≃ D.Snk := f.graphIso.vertexEquiv.subtypeEquiv (by
  intro v
  rw [f.sink_iff,← f.parent_eq,f.graphIso.vertexEquiv.injective.ne_iff])

theorem Iso.code (i : B.Src) (j : B.Snk) (d : Fin 3) :
    D.table.code (f.srcEquiv i) (f.snkEquiv j) = some d ↔ B.table.code i j = some d := by
  rw [D.table_code,B.table_code]
  constructor
  · rintro ⟨a,ha,hc⟩
    obtain ⟨e,rfl⟩ := f.graphIso.edgeEquiv.surjective a
    exact ⟨e,Sym2.map.injective f.graphIso.vertexEquiv.injective
      ((f.graphIso.map_boundary e).symm.trans ha),(f.color_eq e).symm.trans hc⟩
  · rintro ⟨e,he,hc⟩
    exact ⟨_,Graph.iso_endpoints f.graphIso e _ _ he,(f.color_eq e).trans hc⟩

def Iso.tableIso (f : Iso B D) : ColoredIso (coloring B.table) (coloring D.table) where
  source := f.srcEquiv
  sink := f.snkEquiv
  incidence i j := exists_congr (f.code i j)
  color i j h := Option.some.inj ((code_color D.table _ _ _).symm.trans
    ((f.code i j _).mpr (code_color B.table _ _ h)))

theorem Iso.table_roots :
    (∀ (h : IsSource B) (k : IsSource D),f.tableIso.source (B.sourceRoot h) = D.sourceRoot k) ∧
    (∀ (h : IsSink B) (k : IsSink D),f.tableIso.sink (B.sinkRoot h) = D.sinkRoot k) :=
  ⟨fun _ _ => Subtype.ext f.root_eq,fun _ _ => Subtype.ext f.root_eq⟩

end KroneckerManuscriptQuiverDefinitions.ColoredBranch
