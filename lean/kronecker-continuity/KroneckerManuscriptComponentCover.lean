import KroneckerFreeGroupWordGraph
import KroneckerManuscriptFurtherDefinitions
import KroneckerManuscriptGraphHom

/-!
# Universal projections from word-quiver components

For the notation in Definition 7.69, see Weist [22, Section 3.4]. The vertices `false`
and `true` represent the source and sink of K(3), and `Fin 3` indexes the arrows.
For each component `C`, Lemma 7.70 proves the tree property and bijectivity of
`CovProj C` on both incoming and outgoing arrow fibers.

PDF references:
- Definition 7.69 (`def:word-cover-projection`, p. 153)
- Lemma 7.70 (`lem:word-cover-universal`, p. 153)
-/

noncomputable section
set_option autoImplicit false

namespace KroneckerManuscriptQuiverDefinitions.Quiver

/-- Definition 7.12. Underlying graphs, homomorphisms, and subquivers. -/
def Connected (Q : Quiver) : Prop := Q.underlyingGraph.Connected
/-- Definition 7.12. Underlying graphs, homomorphisms, and subquivers. -/
def IsTree (Q : Quiver) : Prop := Q.underlyingGraph.IsTree

/-- Definition 7.12. A component is determined by a complete underlying-graph reachability
class; its quiver is the full subquiver on that class. -/
def IsComponent (Q : Quiver) (U : Set Q.Vert) : Prop :=
  ∃ v : Q.Vert, U = Q.underlyingGraph.componentVertices v

/-- Definition 7.12. Underlying graphs, homomorphisms, and subquivers. -/
def connectedComponent (Q : Quiver) (v : Q.Vert) : Quiver :=
  Q.fullSubquiver (Q.underlyingGraph.componentVertices v)

theorem fullSubquiver_simple (Q : Quiver) (hQ : Q.underlyingGraph.IsSimple)
    (U : Set Q.Vert) : (Q.fullSubquiver U).underlyingGraph.IsSimple := by
  constructor
  · intro e v h
    have hh := congrArg (Sym2.map Subtype.val) h
    exact hQ.1 e.val v.val hh
  · intro e f h
    apply Subtype.ext
    apply hQ.2
    exact congrArg (Sym2.map Subtype.val) h

theorem fullSubquiver_simpleGraph (Q : Quiver) (hQ : Q.underlyingGraph.IsSimple)
    (U : Set Q.Vert) :
    (Q.fullSubquiver U).underlyingGraph.simpleGraph (fullSubquiver_simple Q hQ U) =
      (Q.underlyingGraph.simpleGraph hQ).induce U := by
  ext u v
  change (∃ e : (Q.fullSubquiver U).Edge,
    s((Q.fullSubquiver U).source e,(Q.fullSubquiver U).target e) = s(u,v)) ↔
    ∃ e : Q.Edge, s(Q.source e,Q.target e) = s(u.val,v.val)
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e.val,congrArg (Sym2.map Subtype.val) he⟩
  · rintro ⟨e,he⟩
    rcases Sym2.eq_iff.mp he with h | h
    · refine ⟨⟨e,?_,?_⟩,?_⟩
      · rw [h.1]; exact u.property
      · rw [h.2]; exact v.property
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
    · refine ⟨⟨e,?_,?_⟩,?_⟩
      · rw [h.1]; exact v.property
      · rw [h.2]; exact u.property
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩)

end KroneckerManuscriptQuiverDefinitions.Quiver

namespace KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptQuiverDefinitions
open KroneckerFreeGroupWordGraph KroneckerReducedColorWords

/-! ## The base quiver and the free-group word quiver -/
def K3 : Quiver where
  Vert := Bool
  Edge := Color
  delta _ := (false,true)

def baseIso : K3.Iso (Quiver.ofTyped KroneckerThreeArrowBaseQuiver.baseQuiver) where
  vertexEquiv :=
    (show Bool ≃ Fin 2 from
    { toFun b := if b then 1 else 0
      invFun i := decide (i = 1)
      left_inv b := by cases b <;> rfl
      right_inv i := by fin_cases i <;> rfl })
  arrowEquiv := Equiv.refl _
  map_source _ := rfl
  map_target _ := rfl

/-- Definition 7.69(1). The arrow `(c, w)` goes from `(false, w)` to `(true, w * FreeGroup.of c)`. -/
def WordQuiv3 : Quiver where
  Vert := Vertex
  Edge := Color × FreeGroup Color
  delta a := ((false,a.2),(true,a.2 * FreeGroup.of a.1))

@[simp] theorem word_source (a : WordQuiv3.Edge) :
    WordQuiv3.source a = (false,a.2) := rfl
@[simp] theorem word_target (a : WordQuiv3.Edge) :
    WordQuiv3.target a = (true,a.2 * FreeGroup.of a.1) := rfl

theorem word_simple : WordQuiv3.underlyingGraph.IsSimple := by
  constructor
  · intro e v h
    rcases Sym2.eq_iff.mp h with h | h
    all_goals
      have hb := congrArg Prod.fst (h.1.trans h.2.symm)
      cases hb
  · rintro ⟨c,w⟩ ⟨d,z⟩ h
    rcases Sym2.eq_iff.mp h with h | h
    · have hw : w = z := congrArg Prod.snd h.1
      subst z
      have hc := congrArg Prod.snd h.2
      exact Prod.ext (FreeGroup.of_injective (mul_left_cancel hc)) rfl
    · have hb := congrArg Prod.fst h.1
      cases hb

theorem word_simpleGraph : WordQuiv3.underlyingGraph.simpleGraph word_simple = graph := by
  ext u v
  change (∃ a : Color × FreeGroup Color,
    s((false,a.2),(true,a.2 * FreeGroup.of a.1)) = s(u,v)) ↔ ∃ c,step c u = v
  constructor
  · rintro ⟨⟨c,w⟩,h⟩
    rcases Sym2.eq_iff.mp h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact ⟨c,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      exact ⟨c,by simp [step,mul_assoc]⟩
  · rintro ⟨c,rfl⟩
    rcases u with ⟨b,w⟩
    cases b
    · exact ⟨(c,w),rfl⟩
    · refine ⟨(c,w * (FreeGroup.of c)⁻¹),?_⟩
      simp only [step,Bool.not_true,ite_true,inv_mul_cancel_right]
      exact Sym2.eq_swap

/-! ## Connected components and their tree property -/
abbrev Component := graph.ConnectedComponent

/-- Definition 7.69(2). The full subquiver on the vertices of a connected component of the word
quiver. -/
def componentQuiver (C : Component) : Quiver := WordQuiv3.fullSubquiver C.supp

theorem component_isComponent (C : Component) : WordQuiv3.IsComponent C.supp := by
  obtain ⟨v,hv⟩ := C.nonempty_supp
  refine ⟨v,?_⟩
  ext w
  change w ∈ C.supp ↔ Nonempty (Graph.Walk WordQuiv3.underlyingGraph v w)
  have hc : w ∈ C.supp ↔ graph.Reachable v w := by
    constructor
    · exact C.reachable_of_mem_supp hv
    · intro h
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
      exact (SimpleGraph.ConnectedComponent.sound h).symm.trans hv
  rw [hc]
  constructor
  · intro h
    have h' : (WordQuiv3.underlyingGraph.simpleGraph word_simple).Reachable v w := by
      rwa [word_simpleGraph]
    exact ⟨Graph.Walk.ofSimple word_simple (Classical.choice h')⟩
  · rintro ⟨p⟩
    have h' : (WordQuiv3.underlyingGraph.simpleGraph word_simple).Reachable v w :=
      ⟨p.toSimple word_simple⟩
    rwa [word_simpleGraph] at h'

theorem componentVertices_eq_supp (v : Vertex) :
    WordQuiv3.underlyingGraph.componentVertices v = (graph.connectedComponentMk v).supp := by
  ext w
  change Nonempty (Graph.Walk WordQuiv3.underlyingGraph v w) ↔
    w ∈ (graph.connectedComponentMk v).supp
  constructor
  · rintro ⟨p⟩
    have h : (WordQuiv3.underlyingGraph.simpleGraph word_simple).Reachable v w :=
      ⟨p.toSimple word_simple⟩
    rw [word_simpleGraph] at h
    exact (SimpleGraph.ConnectedComponent.sound h).symm
  · intro hw
    have h := (graph.connectedComponentMk v).reachable_of_mem_supp
      (show v ∈ (graph.connectedComponentMk v).supp from rfl) hw
    have h' : (WordQuiv3.underlyingGraph.simpleGraph word_simple).Reachable v w := by
      rwa [word_simpleGraph]
    exact ⟨Graph.Walk.ofSimple word_simple (Classical.choice h')⟩

theorem isComponent_iff (U : Set WordQuiv3.Vert) :
    WordQuiv3.IsComponent U ↔ ∃ C : Component, U = C.supp := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨graph.connectedComponentMk v,componentVertices_eq_supp v⟩
  · rintro ⟨C,rfl⟩
    exact component_isComponent C

/-- The component graph is the induced graph on C.supp. Its acyclicity
comes from the free-group word graph, and its connectedness comes from C. -/
theorem component_tree (C : Component) : (componentQuiver C).underlyingGraph.IsTree := by
  change (WordQuiv3.fullSubquiver C.supp).underlyingGraph.IsTree
  refine ⟨Quiver.fullSubquiver_simple WordQuiv3 word_simple C.supp,?_⟩
  have hG := Quiver.fullSubquiver_simpleGraph WordQuiv3 word_simple C.supp
  have hH := congrArg (fun G : SimpleGraph Vertex => G.induce C.supp) word_simpleGraph
  exact (congrArg SimpleGraph.IsTree (hG.trans hH)).mpr
    (graph_acyclic.isTree_connectedComponent C)

/-! ## The component projection and its arrow fibers -/

/-- Definition 7.69(2) (`def:word-cover-projection`, p. 153). Forget the word coordinate on vertices and arrows. -/
def CovProj (C : Component) : Quiver.Hom (componentQuiver C) K3 where
  vertex v := v.val.1
  edge a := a.val.1
  map_source _ := rfl
  map_target _ := rfl

@[simp] theorem CovProj_vertex (C : Component) (v : (componentQuiver C).Vert) :
    (CovProj C).vertex v = v.val.1 := rfl
@[simp] theorem CovProj_arrow (C : Component) (a : (componentQuiver C).Edge) :
    (CovProj C).edge a = a.val.1 := rfl

theorem step_mem (C : Component) (c : Color) (v : Vertex) (hv : v ∈ C.supp) :
    step c v ∈ C.supp := C.mem_supp_of_adj_mem_supp hv ⟨c,rfl⟩

theorem projection_surjective (C : Component) : Function.Surjective (CovProj C).vertex := by
  obtain ⟨⟨b,w⟩,hv⟩ := C.nonempty_supp
  intro q
  cases b <;> cases q
  · exact ⟨⟨(false,w),hv⟩,rfl⟩
  · exact ⟨⟨step 0 (false,w),step_mem C 0 (false,w) hv⟩,rfl⟩
  · exact ⟨⟨step 0 (true,w),step_mem C 0 (true,w) hv⟩,rfl⟩
  · exact ⟨⟨(true,w),hv⟩,rfl⟩

/-- The outgoing-fiber inverse at (false,w) sends color c to (c,w).
Membership in the same component follows from `step_mem`. -/
theorem source_bijective (C : Component) (v : (componentQuiver C).Vert) :
    Function.Bijective (Quiver.sourceFiberMap (CovProj C) v) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (congrArg Subtype.val h) ?_
    exact (congrArg (fun z : (componentQuiver C).Vert => z.val.2) a.property).trans
      (congrArg (fun z : (componentQuiver C).Vert => z.val.2) b.property).symm
  · rintro ⟨c,hc⟩
    change Color at c
    rcases v with ⟨⟨b,w⟩,hv⟩
    change false = b at hc
    subst b
    refine ⟨⟨⟨(c,w),hv,?_⟩,rfl⟩,rfl⟩
    exact step_mem C c (false,w) hv

/-- The incoming-fiber inverse at (true,w) sends color c to
(c, w * (FreeGroup.of c)⁻¹). Right cancellation proves injectivity. -/
theorem target_bijective (C : Component) (v : (componentQuiver C).Vert) :
    Function.Bijective (Quiver.targetFiberMap (CovProj C) v) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have hc : a.val.val.1 = b.val.val.1 := congrArg Subtype.val h
    refine Prod.ext hc ?_
    have hw := (congrArg (fun z : (componentQuiver C).Vert => z.val.2) a.property).trans
      (congrArg (fun z : (componentQuiver C).Vert => z.val.2) b.property).symm
    change a.val.val.2 * FreeGroup.of a.val.val.1 = b.val.val.2 * FreeGroup.of b.val.val.1 at hw
    rw [hc] at hw
    exact mul_right_cancel hw
  · rintro ⟨c,hc⟩
    change Color at c
    rcases v with ⟨⟨b,w⟩,hv⟩
    change true = b at hc
    subst b
    let a : (componentQuiver C).Edge :=
      ⟨(c,w * (FreeGroup.of c)⁻¹),step_mem C c (true,w) hv,by
        change (true,(w * (FreeGroup.of c)⁻¹) * FreeGroup.of c) ∈ C.supp
        exact (congrArg (fun z : FreeGroup Color => (true,z) ∈ C.supp)
          (inv_mul_cancel_right w (FreeGroup.of c))).mpr hv⟩
    refine ⟨⟨a,?_⟩,rfl⟩
    apply Subtype.ext
    change (true,(w * (FreeGroup.of c)⁻¹) * FreeGroup.of c) = (true,w)
    simp [mul_assoc]

/-- Lemma 7.70. Bundle the projection, vertex surjectivity, and both fiber bijections. -/
def CovProjCovering (C : Component) : Quiver.Covering (componentQuiver C) K3 where
  toHom := CovProj C
  surjective_vertices := projection_surjective C
  source_bijective := source_bijective C
  target_bijective := target_bijective C

@[simp] theorem CovProjCovering_toHom (C : Component) : (CovProjCovering C).toHom = CovProj C := rfl

/-- Lemma 7.70 (`lem:word-cover-universal`, p. 153): the covering is universal because its source is a tree. -/
theorem CovProj_universal (C : Component) : (CovProjCovering C).IsUniversal := component_tree C

end KroneckerManuscriptQuiverDefinitions.WordQuiver
