import KroneckerGraphClaimTransport
import KroneckerManuscriptFurtherDefinitions
import KroneckerBranchWeights

/-!
# Transport of branch weights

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
open KroneckerGradedProfileWeights
variable {B D E : Data}

theorem Iso.incident (f : Iso B D) (v : B.graph.Vert) (e : B.graph.Edge) :
    f.graphIso.vertexEquiv v ∈ D.graph.boundary (f.graphIso.edgeEquiv e) ↔
    v ∈ B.graph.boundary e := by
  obtain ⟨x,_,y,_,h⟩ := B.bipartition.endpoints e
  rw [Graph.iso_endpoints f.graphIso e x y h,h]
  simp

def Iso.reverse (f : Iso B D) : Iso D B where
  graphIso := {
    vertexEquiv := f.graphIso.vertexEquiv.symm
    edgeEquiv := f.graphIso.edgeEquiv.symm
    map_boundary := by
      intro a
      obtain ⟨e,rfl⟩ := f.graphIso.edgeEquiv.surjective a
      obtain ⟨x,_,y,_,h⟩ := B.bipartition.endpoints e
      rw [Equiv.symm_apply_apply,Graph.iso_endpoints f.graphIso e x y h,h]
      change s(x,y) = s(f.graphIso.vertexEquiv.symm (f.graphIso.vertexEquiv x),
        f.graphIso.vertexEquiv.symm (f.graphIso.vertexEquiv y))
      simp }
  parent_eq := f.graphIso.vertexEquiv.symm_apply_eq.mpr f.parent_eq.symm
  root_eq := f.graphIso.vertexEquiv.symm_apply_eq.mpr f.root_eq.symm
  color_eq e := by simpa using (f.color_eq (f.graphIso.edgeEquiv.symm e)).symm
  source_iff v := by simpa using (f.source_iff (f.graphIso.vertexEquiv.symm v)).symm
  sink_iff v := by simpa using (f.sink_iff (f.graphIso.vertexEquiv.symm v)).symm

def Iso.compose (f : Iso B D) (g : Iso D E) : Iso B E where
  graphIso := {
    vertexEquiv := f.graphIso.vertexEquiv.trans g.graphIso.vertexEquiv
    edgeEquiv := f.graphIso.edgeEquiv.trans g.graphIso.edgeEquiv
    map_boundary := by
      intro e
      obtain ⟨x,_,y,_,h⟩ := B.bipartition.endpoints e
      exact (Graph.iso_endpoints g.graphIso _ _ _ (Graph.iso_endpoints f.graphIso _ _ _ h)).trans
        (by rw [h]; rfl) }
  parent_eq := (congrArg g.graphIso.vertexEquiv f.parent_eq).trans g.parent_eq
  root_eq := (congrArg g.graphIso.vertexEquiv f.root_eq).trans g.root_eq
  color_eq e := (g.color_eq _).trans (f.color_eq e)
  source_iff v := (g.source_iff _).trans (f.source_iff v)
  sink_iff v := (g.sink_iff _).trans (f.sink_iff v)

theorem Iso.sources (f : Iso B D) : sourceCount B = sourceCount D := by
  apply Nat.card_congr
  refine f.graphIso.vertexEquiv.subtypeEquiv ?_
  intro v
  rw [f.source_iff,← f.parent_eq,f.graphIso.vertexEquiv.injective.ne_iff]

private def HasLeaf (B : Data) (d : Fin 3) (v : B.graph.Vert) : Prop :=
  v ∈ B.bipartition.sinks ∧ v ≠ B.parent ∧
    ∃ e, v ∈ B.graph.boundary e ∧ B.color e = d ∧
      ∀ a, v ∈ B.graph.boundary a → a = e

private theorem carry_leaf (f : Iso B D) {d : Fin 3} {v : B.graph.Vert} (h : HasLeaf B d v) :
    HasLeaf D d (f.graphIso.vertexEquiv v) := by
  obtain ⟨hs,hp,e,he,hc,hu⟩ := h
  refine ⟨(f.sink_iff _).mpr hs,fun h => hp (f.graphIso.vertexEquiv.injective
    (h.trans f.parent_eq.symm)),_,(f.incident v e).mpr he,(f.color_eq e).trans hc,?_⟩
  intro a ha
  obtain ⟨b,rfl⟩ := f.graphIso.edgeEquiv.surjective a
  exact congrArg _ (hu b ((f.incident v b).mp ha))

theorem Iso.leaves (f : Iso B D) (d : Fin 3) : leafCount B d = leafCount D d := by
  apply Nat.card_congr
  refine f.graphIso.vertexEquiv.subtypeEquiv ?_
  intro v
  change HasLeaf B d v ↔ HasLeaf D d (f.graphIso.vertexEquiv v)
  refine ⟨carry_leaf f,fun h => ?_⟩
  have he := carry_leaf f.reverse h
  change HasLeaf B d (f.graphIso.vertexEquiv.symm (f.graphIso.vertexEquiv v)) at he
  rwa [Equiv.symm_apply_apply] at he

/-- Definition 7.44(4). The extra parent and the root are fixed by the isomorphism. -/
def branchRelation (d : Fin 3) (side : Data → Prop) :
    Setoid {B : Data // parentColor B = d ∧ side B} where
  r B D := Nonempty (Iso B.val D.val)
  iseqv := by
    constructor
    · intro B
      exact ⟨⟨⟨Equiv.refl _,Equiv.refl _,fun e => by simp⟩,rfl,rfl,fun _ => rfl,
        fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
    · rintro _ _ ⟨f⟩
      exact ⟨f.reverse⟩
    · rintro _ _ _ ⟨f⟩ ⟨g⟩
      exact ⟨f.compose g⟩

/-- Definition 7.44. Colored branches and weights. -/
abbrev SourceBranches (d : Fin 3) := Quotient (branchRelation d IsSource)
/-- Definition 7.44. Colored branches and weights. -/
abbrev SinkBranches (d : Fin 3) := Quotient (branchRelation d IsSink)
variable {R : Type*} [CommSemiring R] (t : R) (y : Fin 3 → R)

/-- Definition 7.44. Colored branches and weights. -/
def BranchWeight (B : Data) := gradedWeight t y (sourceCount B) (leafCount B)

theorem branch_weight_invariant (f : Iso B D) : BranchWeight t y B = BranchWeight t y D := by
  unfold BranchWeight
  rw [f.sources,funext f.leaves]

/-- Definition 7.44(6). The branch weight on isomorphism classes of a prescribed side and parent
color. -/
def branchClassWeight (d : Fin 3) (side : Data → Prop) :
    Quotient (branchRelation d side) → R :=
  Quotient.lift (fun B => BranchWeight t y B.val) (by
    rintro B D ⟨f⟩
    exact branch_weight_invariant t y f)

end KroneckerManuscriptQuiverDefinitions.ColoredBranch

namespace KroneckerMarkedRepresentationClasses
open KroneckerColoredIncidenceIso KroneckerFiniteColoredTables KroneckerBranchWeights
variable {R : Type*} [CommSemiring R] (t : R) (y : Fin 3 → R)

/-- Definition 7.44(7). The tree weight in source and leaf variables. -/
def TreeWeight (T : Tree) := sourceWeight (ofColoring T.incidenceColors) t y

theorem tree_weight_invariant {T U : Tree} (e : ColoredIso T.incidenceColors U.incidenceColors) :
    TreeWeight t y T = TreeWeight t y U :=
  source_weight_iso (((ofColoringIso T.incidenceColors).symm.trans e).trans
    (ofColoringIso U.incidenceColors)) t y

/-- Definition 7.44(7). The weight of a colored tree isomorphism class. -/
def treeClassWeight (n : ℕ) : TreeIsomClass n → R :=
  Quotient.lift (fun T => TreeWeight t y T.val) (by
    rintro A B ⟨e⟩
    exact tree_weight_invariant t y e)

end KroneckerMarkedRepresentationClasses
