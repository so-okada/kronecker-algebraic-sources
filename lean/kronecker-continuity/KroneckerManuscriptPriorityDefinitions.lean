import KroneckerManuscriptArrowOperators
import KroneckerChainBlockNeighbors

/-!
# Cut components, chain edges, and coverings

The covering maps include bijections on incoming and outgoing arrow fibers. Deck
transformations act on dimension vectors by transport along the inverse vertex equivalence.

PDF references:
- Definition 7.9 (`def:cut-components`, p. 101)
- Definition 7.54 (`def:labeled-chain`, p. 137)
- Definition 7.58 (`def:quiver-covering`, p. 142)
- Definition 7.63 (`def:cover-dimension-vectors`, p. 144)
-/
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace KroneckerManuscriptQuiverDefinitions

namespace Representation
/-- Definition 7.19(5). The vertex support RepSupp of R. -/
abbrev RepSupp {Q : Quiver} (R : Representation Q) := R.support
end Representation

/-- Definition 7.63. Supported dimension vectors. -/
def VecSupp {V : Type} (d : V → ℕ) : Set V := {v | 0 < d v}
theorem repSupp_eq_vecSupp {Q : Quiver} (R : Representation Q) :
    R.RepSupp = VecSupp R.dimension := by
  ext v
  exact R.mem_support_iff_dimension_pos v

namespace Graph
/-- Definition 7.9. Edge deletion and cut components. -/
def DelEdge (G : Graph) (e : G.Edge) : Graph where
  Vert := G.Vert
  Edge := {f : G.Edge // f ≠ e}
  boundary f := G.boundary f.val
/-- Definition 7.9. The component containing v, written CtdComp(G;v) in the manuscript. -/
abbrev CtdCompAt (G : Graph) (v : G.Vert) := G.connectedComponent v
/-- Definition 7.5 (`def:graph-subgraphs-components`, p. 100), part (3). The set of components CtdComp(G). -/
def CtdComp (G : Graph) : Set Graph := Set.range G.CtdCompAt
theorem ctdCompAt_mem (G : Graph) (v : G.Vert) : G.CtdCompAt v ∈ G.CtdComp := ⟨v,rfl⟩
theorem ctdComp_eq_empty (G : Graph) [IsEmpty G.Vert] : G.CtdComp = ∅ := by
  ext H
  constructor
  · rintro ⟨v,_⟩; exact isEmptyElim v
  · intro h; exact False.elim h
private theorem sink_exists {G : Graph} (B : G.Bipartition) (e : G.Edge) :
    ∃ b ∈ B.sinks, ∃ x ∈ B.sources, G.boundary e = s(x,b) := by
  obtain ⟨x,hx,b,hb,he⟩ := B.endpoints e
  exact ⟨b,hb,x,hx,he⟩
def sinkEnd {G : Graph} (B : G.Bipartition) (e : G.Edge) : G.Vert :=
  Classical.choose (sink_exists B e)
/-- Definition 7.9. Edge deletion and cut components. -/
def SnkCtdComp (G : Graph) (B : G.Bipartition) (e : G.Edge) : Graph :=
  (G.DelEdge e).CtdCompAt (sinkEnd (G := G) B e)
@[simp] theorem delete_boundary (G : Graph) (e : G.Edge) (f : (G.DelEdge e).Edge) :
    (G.DelEdge e).boundary f = G.boundary f.val := rfl
end Graph

namespace LabeledChain
open KroneckerChainIncidence
/-- Definition 7.54. Parameter n denotes c-1; source i denotes x_(i+1), axial block j denotes z_j,
and middle block i denotes y_(i+1). -/
def Ch (n : ℕ) : Graph := Graph.ofSimpleGraph (KroneckerBipartiteIncidence.incidenceGraph (incidence (n:=n)))
/-- Definition 7.54. Labeled source-trivalent chains. -/
def LeftEdge {n : ℕ} (i : Connector n) : (Ch n).Edge :=
  ⟨s(Sum.inl i, Sum.inr (portBlock i 0)),
    (KroneckerBipartiteIncidence.incidenceGraph incidence).mem_edgeSet.mpr (port_incident i 0)⟩
/-- Definition 7.54. Labeled source-trivalent chains. -/
def MidEdge {n : ℕ} (i : Connector n) : (Ch n).Edge :=
  ⟨s(Sum.inl i, Sum.inr (portBlock i 1)),
    (KroneckerBipartiteIncidence.incidenceGraph incidence).mem_edgeSet.mpr (port_incident i 1)⟩
/-- Definition 7.54. Labeled source-trivalent chains. -/
def RightEdge {n : ℕ} (i : Connector n) : (Ch n).Edge :=
  ⟨s(Sum.inl i, Sum.inr (portBlock i 2)),
    (KroneckerBipartiteIncidence.incidenceGraph incidence).mem_edgeSet.mpr (port_incident i 2)⟩
theorem source_degree {n : ℕ} (i : Connector n) : Fintype.card {j // incidence i j} = 3 :=
  connector_degree i
end LabeledChain

namespace Quiver
/-- Definition 7.58. Coverings, embeddings, and deck transformations. -/
structure Embedding (Q T : Quiver) extends Hom Q T where
  vertex_injective : Function.Injective vertex
  arrow_injective : Function.Injective edge

def sourceFiberMap {Q T : Quiver} (p : Hom Q T) (v : Q.Vert) :
    {a : Q.Arrow // Q.source a = v} → {a : T.Arrow // T.source a = p.vertex v} :=
  fun a => ⟨p.edge a.val, (p.map_source a.val).trans (congrArg p.vertex a.property)⟩
def targetFiberMap {Q T : Quiver} (p : Hom Q T) (v : Q.Vert) :
    {a : Q.Arrow // Q.target a = v} → {a : T.Arrow // T.target a = p.vertex v} :=
  fun a => ⟨p.edge a.val, (p.map_target a.val).trans (congrArg p.vertex a.property)⟩
/-- Definition 7.58. Coverings, embeddings, and deck transformations. -/
structure Covering (Q T : Quiver) extends Hom Q T where
  surjective_vertices : Function.Surjective vertex
  source_bijective : ∀ v, Function.Bijective (sourceFiberMap toHom v)
  target_bijective : ∀ v, Function.Bijective (targetFiberMap toHom v)
/-- Definition 7.58. Coverings, embeddings, and deck transformations. -/
def Covering.IsUniversal {Q T : Quiver} (_p : Covering Q T) : Prop := Q.underlyingGraph.IsTree
/-- Definition 7.58. Coverings, embeddings, and deck transformations. -/
structure Deck {Q T : Quiver} (p : Hom Q T) where
  iso : Q.Iso Q
  vertex_over : ∀ v, p.vertex (iso.vertexEquiv v) = p.vertex v
  arrow_over : ∀ a, p.edge (iso.arrowEquiv a) = p.edge a

/-- Definition 7.63 (`def:cover-dimension-vectors`, p. 144), part (2). Act by the inverse vertex map. -/
def DeckAction {Q T : Quiver} {p : Hom Q T} (δ : Deck p) (d : Q.Vert → ℕ) : Q.Vert → ℕ :=
  fun v => d (δ.iso.vertexEquiv.symm v)
/-- Definition 7.63 (`def:cover-dimension-vectors`, p. 144), part (2). The orbit of a dimension vector. -/
def DeckClass {Q T : Quiver} (p : Hom Q T) (d : Q.Vert → ℕ) : Set (Q.Vert → ℕ) :=
  {e | ∃ δ : Deck p, e = DeckAction δ d}
@[simp] theorem deck_action_at_image {Q T : Quiver} {p : Hom Q T}
    (δ : Deck p) (d : Q.Vert → ℕ) (v : Q.Vert) :
    DeckAction δ d (δ.iso.vertexEquiv v) = d v := by simp [DeckAction]
theorem deck_action_support {Q T : Quiver} {p : Hom Q T}
    (δ : Deck p) (d : Q.Vert → ℕ) :
    VecSupp (DeckAction δ d) = δ.iso.vertexEquiv '' VecSupp d := by
  ext v
  constructor
  · intro hv
    exact ⟨δ.iso.vertexEquiv.symm v, hv, δ.iso.vertexEquiv.apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [VecSupp, DeckAction] using hw
theorem deck_action_finite_support {Q T : Quiver} {p : Hom Q T}
    (δ : Deck p) (d : Q.Vert → ℕ) (h : (VecSupp d).Finite) :
    (VecSupp (DeckAction δ d)).Finite := by
  rw [deck_action_support]
  exact h.image _
end Quiver

/-- Definition 7.63. Supported dimension vectors. -/
def DimVecFin (Q : Quiver) := {d : Q.Vert → ℕ // (VecSupp d).Finite}
/-- Definition 7.63. Supported dimension vectors. -/
def VecSrcDim {Q : Quiver} (B : Q.Bipartition) (d : DimVecFin Q) : ℕ :=
  ∑ v ∈ d.property.toFinset, if v ∈ B.sources then d.val v else 0
/-- Definition 7.63. Supported dimension vectors. -/
def VecSnkDim {Q : Quiver} (B : Q.Bipartition) (d : DimVecFin Q) : ℕ :=
  ∑ v ∈ d.property.toFinset, if v ∈ B.sinks then d.val v else 0
/-- Definition 7.75. Deck orbits and stability weights. -/
def CovDim {Q : Quiver} (B : Q.Bipartition) (a b : ℕ) : Set (DimVecFin Q) :=
  {d | VecSrcDim B d = a ∧ VecSnkDim B d = b}
/-- Definition 7.75(2). The covering weight on a dimension vector, with positive coefficient on the
sink sum. -/
def CoverWeight {Q : Quiver} (B : Q.Bipartition) (a b : ℕ) (e : DimVecFin Q) : ℤ :=
  (a : ℤ) * VecSnkDim B e - (b : ℤ) * VecSrcDim B e

theorem compatible_weight_zero {Q : Quiver} (B : Q.Bipartition) (a b : ℕ)
    (d : DimVecFin Q) (h : d ∈ CovDim B a b) : CoverWeight B a b d = 0 := by
  rcases h with ⟨hs,ht⟩
  simp [CoverWeight,hs,ht,mul_comm]
end KroneckerManuscriptQuiverDefinitions
