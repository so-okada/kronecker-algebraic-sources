import KroneckerManuscriptRevision

/-!
# Adjacency, flow sums, and marked representations

A vacant slot is a sink-color pair. MarkedObject records an ordered tuple; the distinctness
condition for the counted classes is imposed separately by SlotObject in
KroneckerManuscriptMarkedClasses.

PDF references:
- Definition 7.4 (`def:graph-adjacency-degree`, p. 99)
- Definition 7.36 (`def:flows-vertex-sums`, p. 115)
- Definition 7.28 (`def:colored-representation-markings`, p. 108)
-/

noncomputable section
open Classical
set_option autoImplicit false
namespace KroneckerManuscriptQuiverDefinitions

namespace Graph
/-- Definition 7.4. Adjacency, degree, and leaves. -/
 def AdjVert (G : Graph) (v : G.Vert) : Set G.Vert :=
   {u | ∃ e, G.boundary e = s(v,u)}
 /-- Definition 7.7(2). The neighbors of i in the source set. -/
 def SrcAdj {G : Graph} (B : G.Bipartition) (i : G.Vert) : Set G.Vert :=
   G.AdjVert i ∩ B.sources
 /-- Definition 7.7(2). The neighbors of v in the sink set. -/
 def SnkAdj {G : Graph} (B : G.Bipartition) (v : G.Vert) : Set G.Vert :=
   G.AdjVert v ∩ B.sinks
/-- Definition 7.4. Adjacency, degree, and leaves. -/
 def IncEdge (G : Graph) (v : G.Vert) : Set G.Edge :=
   {e | ∃ u, G.boundary e = s(v,u)}
 /-- Definition 7.36(1). A flow assigns a real number to each edge of the graph. -/
 abbrev Flow (G : Graph) := G.Edge → ℝ
 /-- Definition 7.36. Incident edge sums prescribed by α at sources and ξ at sinks. -/
 def FlowSumEquations (G : Graph) [Fintype G.Edge] (B : G.Bipartition)
     (α ξ : G.Vert → ℝ) (f : G.Flow) : Prop :=
   (∀ v ∈ B.sources, ∑ e : G.Edge, (if e ∈ G.IncEdge v then f e else 0) = α v) ∧
   (∀ i ∈ B.sinks, ∑ e : G.Edge, (if e ∈ G.IncEdge i then f e else 0) = ξ i)
 /-- Definition 7.36. The set of flows with the prescribed vertex sums. -/
 def FlowWithSums (G : Graph) [Fintype G.Edge] (B : G.Bipartition)
     (α ξ : G.Vert → ℝ) : Set G.Flow := {f | G.FlowSumEquations B α ξ f}
end Graph
namespace Quiver
/-- Definition 7.12. Underlying graphs, homomorphisms, and subquivers. -/
 def AdjVert (Q : Quiver) (v : Q.Vert) : Set Q.Vert := Q.underlyingGraph.AdjVert v
 /-- Definition 7.13. The source neighbors in the underlying bipartite graph, as in Definition
 7.7(2). -/
 def SrcAdj {Q : Quiver} (B : Q.Bipartition) (i : Q.Vert) : Set Q.Vert :=
   Q.AdjVert i ∩ B.sources
 /-- Definition 7.13. The sink neighbors in the underlying bipartite graph, as in Definition
 7.7(2). -/
 def SnkAdj {Q : Quiver} (B : Q.Bipartition) (v : Q.Vert) : Set Q.Vert :=
   Q.AdjVert v ∩ B.sinks
 /-- Definition 7.12(1). The arrows incident to v, whether v is the tail or the head. -/
 def IncEdgeQuiv (Q : Quiver) (v : Q.Vert) : Set Q.Edge :=
   {e | Q.source e = v ∨ Q.target e = v}
end Quiver
namespace ColoredQuiver
/-- Definition 7.18 (`def:colored-bipartite-quivers`, p. 104), part (2). Unused sink-color pairs. -/
 def ColVacSlot {C : Type} (Q : ColoredQuiver C) (B : Q.1.Bipartition) :
     Set (Q.1.Vert × C) :=
   {p | p.1 ∈ B.sinks ∧ ∀ e, Q.1.target e = p.1 → Q.QCol e ≠ p.2}
end ColoredQuiver

/-- Definition 7.28. A bipartite colored representation; the bipartition is part of the data. -/
structure BipartiteColRep (C : Type) where
  quiver : ColoredQuiver C
  bipartition : quiver.1.Bipartition
  representation : ColoredRepresentation quiver

/-- Definition 7.28(1). The class of colored representations isomorphic to R by maps preserving
both parts. -/
def CIsomClass {C : Type} (R : BipartiteColRep C) : Set (BipartiteColRep C) :=
  {S | ∃ f : ColoredRepresentationIso R.representation S.representation,
    R.bipartition.Iso S.bipartition f.coloredIso.quiverIso}

/-- Definition 7.28(2) (`def:colored-representation-markings`, p. 108). A colored bipartite
representation with an ordered k-tuple of vacant slots. Repetitions are allowed. -/
structure MarkedObject (C : Type) (k : ℕ) extends BipartiteColRep C where
  marking : Fin k → quiver.1.Vert × C
  vacant : ∀ j, marking j ∈ quiver.ColVacSlot bipartition

/-- Definition 7.28(4) (`def:colored-representation-markings`, p. 108). The isomorphism class of R
under color-preserving maps that preserve the bipartition and each mark in order. -/
def MarkedCIsom {C : Type} {k : ℕ} (R : MarkedObject C k) : Set (MarkedObject C k) :=
  {S | ∃ f : ColoredRepresentationIso R.representation S.representation,
    R.bipartition.Iso S.bipartition f.coloredIso.quiverIso ∧
    ∀ j, (f.coloredIso.quiverIso.vertexEquiv (R.marking j).1, (R.marking j).2) = S.marking j}

/-- Definition 7.28(3). An object of the category with fixed colored quiver, bipartition and
ordered marking. -/
structure MarkedColRep {C : Type} (Q : ColoredQuiver C) (B : Q.1.Bipartition)
    {k : ℕ} (s : Fin k → Q.1.Vert × C)
    (hs : ∀ j, s j ∈ Q.ColVacSlot B) where
  representation : ColoredRepresentation Q
namespace MarkedColRep
variable {C : Type} {Q : ColoredQuiver C} {B : Q.1.Bipartition}
  {k : ℕ} {s : Fin k → Q.1.Vert × C} {hs : ∀ j, s j ∈ Q.ColVacSlot B}
/-- Definition 7.28. Isomorphisms and markings of colored representations. -/
structure Hom (R S : MarkedColRep Q B s hs) where
  map : ColoredRepresentationHom R.representation S.representation
  sources : ∀ v ∈ B.sources, map.coloredHom.quiverHom.vertex v ∈ B.sources
  sinks : ∀ v ∈ B.sinks, map.coloredHom.quiverHom.vertex v ∈ B.sinks
  fixes : ∀ j, map.coloredHom.quiverHom.vertex (s j).1 = (s j).1
 /-- Definition 7.28(3). The identity morphism with the ordered marking fixed. -/
 def Hom.id (R : MarkedColRep Q B s hs) : Hom R R :=
   ⟨ColoredRepresentationHom.id R.representation, fun _ h => h, fun _ h => h, fun _ => rfl⟩
 /-- Definition 7.28(3). Composition of morphisms fixing the ordered marking. -/
 def Hom.comp {R S T : MarkedColRep Q B s hs} (g : Hom S T) (f : Hom R S) : Hom R T where
   map := g.map.comp f.map
   sources v h := g.sources _ (f.sources v h)
   sinks v h := g.sinks _ (f.sinks v h)
   fixes j := (congrArg g.map.coloredHom.quiverHom.vertex (f.fixes j)).trans (g.fixes j)
 @[ext] theorem Hom.ext {R S : MarkedColRep Q B s hs} {f g : Hom R S}
     (h : f.map = g.map) : f = g := by
   cases f; cases g; cases h; rfl
 instance category : CategoryTheory.Category (MarkedColRep Q B s hs) where
   Hom := Hom
   id := Hom.id
   comp f g := g.comp f
   id_comp f := by apply Hom.ext; exact ColoredRepresentationHom.comp_id f.map
   comp_id f := by apply Hom.ext; exact ColoredRepresentationHom.id_comp f.map
   assoc f g h := by apply Hom.ext; exact (ColoredRepresentationHom.comp_assoc h.map g.map f.map).symm
end MarkedColRep
end KroneckerManuscriptQuiverDefinitions
