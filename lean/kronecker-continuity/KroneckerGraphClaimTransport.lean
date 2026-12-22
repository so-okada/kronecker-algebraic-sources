import KroneckerManuscriptTreeRigidity
import KroneckerCanonicalClaimDetails
import KroneckerMarkedRepresentationClasses
import KroneckerSplitGluingLemmas

/-!
# Graphs, quivers and marked objects in §7

Compare walks with simple-graph walks and bipartite graphs with incidence
tables. Relate the manuscript definitions to the rank condition on moduli
data, vertex dimensions and isomorphisms preserving the ordered marks.
Identify the incident-edge sums in Definition 7.36 with the row and column
sums used in Lemma 7.41.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace KroneckerManuscriptQuiverDefinitions.Graph
open KroneckerBipartiteIncidence KroneckerManuscriptTreeRigidity
variable {G : Graph}

private theorem simple_lists (h : G.IsSimple) {u v : G.Vert} (p : Walk G u v) :
    (p.toSimple h).support = p.vertices ∧ (p.toSimple h).edges = p.edges.map G.boundary := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons e he p ih =>
    simp only [Walk.toSimple,SimpleGraph.Walk.support_cons,SimpleGraph.Walk.edges_cons,
      Walk.vertices,Walk.edges,List.map_cons,ih.1,ih.2,he,and_self]

/-- Definition 7.1 (`def:graphs`, p. 98). On a simple graph, passing to the
simple-graph walk preserves and reflects the simple-path condition. -/
theorem Walk.simplePath_iff_isPath (h : G.IsSimple) {u v : G.Vert} (p : Walk G u v) :
    p.IsSimplePath ↔ (p.toSimple h).IsPath := by
  simp only [Walk.IsSimplePath, SimpleGraph.Walk.isPath_def, (simple_lists h p).1]

theorem Walk.cycle_iff_simple (h : G.IsSimple) {u : G.Vert} (p : Walk G u u) :
    p.IsCycle ↔ (p.toSimple h).IsCycle := by
  let q := p.toSimple h
  have hn : q ≠ .nil ↔ p.edges ≠ [] := by
    have ha : q ≠ .nil ↔ q.edges ≠ [] := by cases q <;> simp
    rw [ha,show q.edges = p.edges.map G.boundary from (simple_lists h p).2]
    simp
  change p.IsCycle ↔ q.IsCycle
  rw [SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,hn,
    q.tail_support_perm_dropLast_support.nodup_iff,
    show q.support = p.vertices from (simple_lists h p).1,
    show q.edges = p.edges.map G.boundary from (simple_lists h p).2]
  exact ⟨fun a => ⟨a.2.2.map h.2,a.1,a.2.1⟩,fun a =>
    ⟨a.2.1,a.2.2,List.Nodup.of_map G.boundary a.1⟩⟩

private theorem simple_roundtrip (h : G.IsSimple) {u v : G.Vert}
    (p : (G.simpleGraph h).Walk u v) : (Walk.ofSimple h p).toSimple h = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [Walk.ofSimple,Walk.toSimple,ih]

theorem forest_iff_no_cycle (G : Graph) :
    G.IsForest ↔ G.IsSimple ∧ ∀ (u : G.Vert) (p : Walk G u u), ¬ p.IsCycle := by
  constructor
  · rintro ⟨h,ha⟩
    exact ⟨h,fun _ p hp => ha _ ((p.cycle_iff_simple h).mp hp)⟩
  · rintro ⟨h,ha⟩
    refine ⟨h,?_⟩
    intro u p hp
    apply ha u (Walk.ofSimple h p)
    rw [Walk.cycle_iff_simple h,simple_roundtrip]
    exact hp

private theorem opposite (B : G.Bipartition) {u v : G.Vert}
    (h : ∃ e, G.boundary e = s(u,v)) :
    (u ∈ B.sources ∧ v ∈ B.sinks) ∨ (v ∈ B.sources ∧ u ∈ B.sinks) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨x,hx,y,hy,hxy⟩ := B.endpoints e
  rcases Sym2.eq_iff.mp (he.symm.trans hxy) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩

private def sides (B : G.Bipartition) : (↥B.sources ⊕ ↥B.sinks) ≃ G.Vert := by
  refine Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) ⟨?_,?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have he : x.val = y.val := h
      exact False.elim (Set.disjoint_left.mp B.disjoint x.property (he.symm ▸ y.property))
    · have he : x.val = y.val := h
      exact False.elim (Set.disjoint_left.mp B.disjoint y.property (he ▸ x.property))
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro v
    have hv : v ∈ B.sources ∪ B.sinks := B.exhaustive.symm ▸ Set.mem_univ v
    rcases hv with h|h
    · exact ⟨.inl ⟨v,h⟩,rfl⟩
    · exact ⟨.inr ⟨v,h⟩,rfl⟩

private abbrev R (B : G.Bipartition) (i : B.sources) (j : B.sinks) :=
  ∃ e, G.boundary e = s(i.val,j.val)

private def sidesIso (B : G.Bipartition) (h : G.IsSimple) :
    incidenceGraph (R B) ≃g G.simpleGraph h where
  toEquiv := sides B
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · refine iff_false_intro ?_
      intro a
      rcases opposite B (u:=x.val) (v:=y.val) a with a|a
      · exact Set.disjoint_left.mp B.disjoint y.property a.2
      · exact Set.disjoint_left.mp B.disjoint x.property a.2
    · rfl
    · exact (show (G.simpleGraph h).Adj x.val y.val ↔ (G.simpleGraph h).Adj y.val x.val from ⟨fun a => a.symm, fun a => a.symm⟩)
    · refine iff_false_intro ?_
      intro a
      rcases opposite B (u:=x.val) (v:=y.val) a with a|a
      · exact Set.disjoint_left.mp B.disjoint a.1 x.property
      · exact Set.disjoint_left.mp B.disjoint a.1 y.property

private def sideColors {C : Type} (B : G.Bipartition) (κ : G.Edge → C)
    (hk : G.ProperEdgeColoring κ) : ProperColoring (K:=C) (R B) where
  color _ _ h := κ h.choose
  at_source i j k he := by
    have h : j.property.choose = k.property.choose := by
      by_contra hn
      exact hk.2 _ _ _ _ _ j.property.choose_spec k.property.choose_spec hn he
    have hb := j.property.choose_spec
    rw [h,k.property.choose_spec] at hb
    apply Subtype.ext
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hb with h'|h'
    · exact h'.2.symm
    · exact h'.1.symm.trans h'.2.symm
  at_sink j i k he := by
    have h : i.property.choose = k.property.choose := by
      by_contra hn
      exact hk.2 _ _ _ _ _ (i.property.choose_spec.trans Sym2.eq_swap)
        (k.property.choose_spec.trans Sym2.eq_swap) hn he
    have hb := i.property.choose_spec
    rw [h,k.property.choose_spec] at hb
    apply Subtype.ext
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hb with h'|h'
    · exact h'.1.symm
    · exact h'.2.symm.trans h'.1.symm

/-- Lemma 7.8 for the original graph, with both vertex and edge maps. -/
theorem proper_tree_rigidity [Finite G.Vert] {C : Type} (B : G.Bipartition)
    (hT : G.IsTree) (κ : G.Edge → C) (hk : G.ProperEdgeColoring κ)
    (φ : G.Iso G) (hc : ∀ e, κ (φ.edgeEquiv e) = κ e)
    (hi : ∀ v, φ.vertexEquiv v ∈ B.sources ↔ v ∈ B.sources)
    (hj : ∀ v, φ.vertexEquiv v ∈ B.sinks ↔ v ∈ B.sinks) :
    (∀ v, φ.vertexEquiv v = v) ∧ (∀ e, φ.edgeEquiv e = e) := by
  classical
  let := Fintype.ofFinite G.Vert
  obtain ⟨h,ht⟩ := hT
  let S : ↥B.sources ≃ ↥B.sources := φ.vertexEquiv.subtypeEquiv (fun v => (hi v).symm)
  let T : ↥B.sinks ≃ ↥B.sinks := φ.vertexEquiv.subtypeEquiv (fun v => (hj v).symm)
  have hadj (i : B.sources) (j : B.sinks) : R B (S i) (T j) ↔ R B i j := by
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨e,rfl⟩ := φ.edgeEquiv.surjective a
      refine ⟨e,Sym2.map.injective φ.vertexEquiv.injective ?_⟩
      exact (φ.map_boundary e).symm.trans ha
    · rintro ⟨a,ha⟩
      exact ⟨_,iso_endpoints φ a _ _ ha⟩
  let D := sideColors B κ hk
  have color (i : B.sources) (j : B.sinks) (a : R B i j) :
      D.color (S i) (T j) ((hadj i j).mpr a) = D.color i j a := by
    let b := (hadj i j).mpr a
    have he : b.choose = φ.edgeEquiv a.choose :=
      h.2 (b.choose_spec.trans (iso_endpoints φ _ _ _ a.choose_spec).symm)
    exact (congrArg κ he).trans (hc _)
  let e : ColoredIso D D := ⟨S,T,hadj,color⟩
  have he := Unrooted.unrooted_rigidity D ((sidesIso B h).isTree_iff.mpr ht) e
  have hv : ∀ v, φ.vertexEquiv v = v := by
    intro v
    obtain ⟨i,rfl⟩ := (sides B).surjective v
    cases i with
    | inl i => exact congrArg (fun f : ColoredIso D D => (f.source i).val) he
    | inr j => exact congrArg (fun f : ColoredIso D D => (f.sink j).val) he
  exact ⟨hv,congrFun (Hom.edge_eq_of_vertex_eq h φ.toHom (Hom.id G) (funext hv))⟩

end KroneckerManuscriptQuiverDefinitions.Graph

namespace KroneckerManuscriptQuiverDefinitions

/-- Definition 7.11 (`def:directed-paths`, p. 102). A strict increase along
arrows rules out a directed cycle of positive length. -/
theorem Quiver.acyclic_of_rank (Q : Quiver) (rank : Q.Vert → ℕ)
    (hr : ∀ e, rank (Q.source e) < rank (Q.target e)) : Q.Acyclic := by
  rintro ⟨c⟩
  have bound (i : Fin (c.length + 1)) : rank (c.vertex 0) + i.val ≤ rank (c.vertex i) := by
    induction i using Fin.induction with
    | zero => exact le_rfl
    | succ i ih =>
      have hi := hr (c.arrow i)
      rw [c.source_eq, c.target_eq] at hi
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hi)
  have h := bound (Fin.last c.length)
  rw [c.closed] at h
  change rank (c.vertex 0) + c.length ≤ rank (c.vertex 0) at h
  have hp := c.positive
  omega

/-- Definition 7.11 (`def:directed-paths`, p. 102) for the quiver underlying
a ranked datum in the moduli-space proofs. -/
theorem Quiver.acyclic_of_moduli (D : KroneckerPublishedModuli.Datum)
    (h : KroneckerPublishedModuli.Acyclic D) :
    (Quiver.mk D.V D.A (fun e => (D.source e, D.target e))).Acyclic := by
  obtain ⟨rank, hr⟩ := h
  exact Quiver.acyclic_of_rank _ rank hr

/-- Definition 7.13(3) (`def:bipartite-quivers`, p. 103). Once the two parts
are fixed, simplicity is equivalent to injectivity of ordered endpoints. -/
theorem Quiver.simpleBipartite_iff {Q : Quiver} (B : Q.Bipartition) :
    Q.SimpleBipartite ↔ Function.Injective Q.delta := by
  constructor
  · intro h e f hef
    apply h.2.2
    exact congrArg (fun p : Q.Vert × Q.Vert => Sym2.mk p.1 p.2) hef
  · exact fun h => ⟨⟨B⟩, B.underlying_simple h⟩

namespace Representation
open Module
variable {Q : Quiver} {R : Representation Q}

/-- Definition 7.19(7) (`def:quiver-representations`, p. 105). A subrepresentation
is zero precisely when its dimension vector vanishes. -/
theorem SubRep.isZero_iff_dimension (W : R.SubRep) :
    SubRep.IsZero W ↔ ∀ v, (SubRep.toRepresentation W).dimension v = 0 := by
  change (∀ v, W.space v = ⊥) ↔ ∀ v, Module.finrank ℂ (W.space v) = 0
  simp only [Submodule.finrank_eq_zero]

/-- Definition 7.19(7) (`def:quiver-representations`, p. 105). Properness is
equivalent to a strict dimension drop at some vertex. -/
theorem SubRep.isProper_iff_dimension (W : R.SubRep) :
    SubRep.IsProper W ↔ ∃ v, (SubRep.toRepresentation W).dimension v < R.dimension v := by
  change (∃ v, W.space v ≠ ⊤) ↔ ∃ v, Module.finrank ℂ (W.space v) < Module.finrank ℂ (R.Space v)
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    simpa only [finrank_top] using
      Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hv)
  · rintro ⟨v, hv⟩
    refine ⟨v, fun he => ?_⟩
    rw [he, finrank_top] at hv
    exact lt_irrefl _ hv

end Representation

/-- Definition 7.28(2) (`def:colored-representation-markings`, p. 108).
Distinctness of the ordered vertex-color pairs is invariant under marked isomorphism. -/
theorem MarkedObject.distinct_iff_of_iso {C : Type} {k : ℕ} {R S : MarkedObject C k}
    (h : S ∈ MarkedCIsom R) : R.Distinct ↔ S.Distinct := by
  obtain ⟨f, _, hm⟩ := h
  let e := Equiv.prodCongr f.coloredIso.quiverIso.vertexEquiv (Equiv.refl C)
  have he (j : Fin k) : e (R.marking j) = S.marking j := hm j
  constructor
  · intro hR i j hij
    exact hR (e.injective ((he i).trans (hij.trans (he j).symm)))
  · intro hS i j hij
    exact hS ((he i).symm.trans ((congrArg e hij).trans (he j)))

end KroneckerManuscriptQuiverDefinitions

namespace KroneckerManuscriptQuiverDefinitions.Graph.SourceTrivalentTree
open KroneckerIncidenceDivergence KroneckerFlowEdgeExtension
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable (T : SourceTrivalentTree)

/-- The graph of the skeleton in Definition 7.36 (`def:flows-vertex-sums`, p. 115).
Keep each incidence pair as the edge indexing the flow. -/
@[reducible] def flowGraph : Graph where
  Vert := T.Source ⊕ T.Sink
  Edge := KroneckerIncidenceDivergence.Edge T.incidence
  boundary e := s(Sum.inl e.val.1, Sum.inr e.val.2)

/-- The two parts index the prescribed source and sink sums in Definition 7.36. -/
def flowParts : T.flowGraph.Bipartition where
  sources := Set.range Sum.inl
  sinks := Set.range Sum.inr
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h)
  exhaustive := Set.eq_univ_of_forall (by
    rintro (i | j)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩)
  endpoints e := ⟨_, ⟨e.val.1, rfl⟩, _, ⟨e.val.2, rfl⟩, rfl⟩

private theorem incident_source (e : KroneckerIncidenceDivergence.Edge T.incidence) (i : T.Source) :
    e ∈ T.flowGraph.IncEdge (.inl i) ↔ e.val.1 = i := by
  constructor
  · rintro ⟨v, hv⟩
    rcases Sym2.eq_iff.mp hv with h | h
    · exact Sum.inl.inj h.1
    · cases h.2
  · intro h
    exact ⟨.inr e.val.2, congrArg (fun k => s(Sum.inl k, Sum.inr e.val.2)) h⟩

private theorem incident_sink (e : KroneckerIncidenceDivergence.Edge T.incidence) (j : T.Sink) :
    e ∈ T.flowGraph.IncEdge (.inr j) ↔ e.val.2 = j := by
  constructor
  · rintro ⟨v, hv⟩
    rcases Sym2.eq_iff.mp hv with h | h
    · cases h.1
    · exact Sum.inr.inj h.2
  · intro h
    refine ⟨.inl e.val.1, ?_⟩
    exact (congrArg (fun k => s(Sum.inl e.val.1, Sum.inr k)) h).trans Sym2.eq_swap

/-- Definition 7.36 (`def:flows-vertex-sums`, p. 115) on a skeleton.
Extending an edge function by zero gives exactly the two sums used for gluing. -/
theorem flowSumEquations_iff (x : ℝ) (a : T.Sink → ℕ) (f : KroneckerIncidenceDivergence.Edge T.incidence → ℝ) :
    T.flowGraph.FlowSumEquations T.flowParts (fun _ => x + 1)
      (Sum.elim (fun _ => 0) (fun j => x - a j)) f ↔
      KroneckerSkeletonFlowExistence.FlowEquations x a f := by
  have row (i : T.Source) :
      (∑ e : KroneckerIncidenceDivergence.Edge T.incidence, if e ∈ T.flowGraph.IncEdge (.inl i) then f e else 0) =
        ∑ j, extendFlow f i j := by
    rw [extended_row, divergence_left]
    simp only [T.incident_source]
  have col (j : T.Sink) :
      (∑ e : KroneckerIncidenceDivergence.Edge T.incidence, if e ∈ T.flowGraph.IncEdge (.inr j) then f e else 0) =
        ∑ i, extendFlow f i j := by
    rw [extended_column, divergence_right, neg_neg]
    simp only [T.incident_sink]
  constructor
  · intro h
    exact ⟨fun i => (row i).symm.trans (h.1 _ ⟨i, rfl⟩),
      fun j => (col j).symm.trans (h.2 _ ⟨j, rfl⟩)⟩
  · intro h
    constructor
    · rintro _ ⟨i, rfl⟩
      exact (row i).trans (h.1 i)
    · rintro _ ⟨j, rfl⟩
      exact (col j).trans (h.2 j)

end KroneckerManuscriptQuiverDefinitions.Graph.SourceTrivalentTree

namespace KroneckerSplitGluingLemmas.ProperGluingData
attribute [local instance] Classical.propDecidable

/-- Lemma 7.41, Claim 3 (`lem:flow-stability`, p. 120), stated with the
prescribed sums and positive flow of Definition 7.36. -/
theorem stable_iff_positiveFlow (D : ProperGluingData) (f : D.S.flowGraph.Flow)
    (hf : f ∈ D.S.flowGraph.FlowWithSums D.S.flowParts (fun _ => D.x + 1)
      (Sum.elim (fun _ => 0) D.xi)) :
    D.toZeroSumGlueData.GlueKingStable ↔ D.S.flowGraph.PositiveFlow f := by
  have hm : f ∈ D.flows := (D.S.flowSumEquations_iff D.x D.sourceDimensionAt f).mp hf
  exact D.stable_iff_positive f hm

end KroneckerSplitGluingLemmas.ProperGluingData

namespace KroneckerMarkedRepresentationClasses
open KroneckerColoredIncidenceIso KroneckerFiniteColoredTables
open KroneckerSaturatedTableAction KroneckerMarkedCarrierTransport KroneckerColoredTableTransport

/-- Definition 7.44(7). Colored trees with n sources. -/
abbrev TreeAt (n : ℕ) := {T : Tree // Fintype.card T.Source = n}
/-- Definition 7.44(7). The isomorphism relation on colored trees with n sources. -/
def treeRelation (n : ℕ) : Setoid (TreeAt n) where
  r T U := Nonempty (ColoredIso T.val.incidenceColors U.val.incidenceColors)
  iseqv := ⟨fun _ => ⟨1⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
/-- Definition 7.44(7). The type of colored tree isomorphism classes with n sources. -/
abbrev TreeIsomClass (n : ℕ) := Quotient (treeRelation n)

/-- Lemma 7.45(1). Arbitrary finite carriers are allowed, also when n = 0. -/
theorem tree_classes_finite (n : ℕ) : Finite (TreeIsomClass n) := by
  classical
  let F : SaturatedTable (Fin n) (Fin (2*n+1)) → TreeIsomClass n :=
    fun M => Quotient.mk (treeRelation n) ⟨tableTree M,Fintype.card_fin n⟩
  apply Finite.of_surjective F
  intro q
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
    refine ⟨transportSaturated B s t,Eq.symm ?_⟩
    apply Quotient.sound
    exact ⟨(ofColoringIso C).trans (transportIso B.val s t)⟩
end KroneckerMarkedRepresentationClasses
