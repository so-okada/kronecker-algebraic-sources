import KroneckerIncidencePresentation
import KroneckerChainClaimTransport
import KroneckerCanonicalClaimDetails
import KroneckerGluedSupportTree

/-!
# Gluing representations at the prescribed slots

Manuscript references include Lemma 7.41, Definition 7.64.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open KroneckerManuscriptQuiverDefinitions
attribute [local instance] Classical.propDecidable Classical.decEq

namespace KroneckerManuscriptQuiverDefinitions.ZeroSumGlueData
open KroneckerRetainedBlockSupport KroneckerActualSlotGluing KroneckerGluedLinearRepresentation
open KroneckerGluedSupportGraph KroneckerActualGluedColorTransport KroneckerIncidencePresentation
open KroneckerLinearCoverBlocks
variable (D : ZeroSumGlueData)

abbrev colors (j : D.S.Sink) := retainedColoring (D.T j).incidenceColors
abbrev Assignment := SlotAssignment D.blocks D.S.incidence D.colors
abbrev supp := ColoredRepresentation.SuppColQuiv (Q:=D.toGlueData.quiver) D.Glue

theorem full_support (v : D.toGlueData.quiver.1.Vert) : v ∈ D.Glue.support := by
  rcases v with i|⟨b,s|t⟩
  · exact inferInstanceAs (Nontrivial ℂ)
  · apply (Representation.mem_support_iff_dimension_pos _ _).mpr
    change 0 < Module.finrank ℂ (KroneckerReflectionKernel.Kernel {x // (D.T b).incidence x s.val})
    rw [KroneckerSupportedReflectionKernel.kernel_dimension_all]
    have h := s.property
    omega
  · exact inferInstanceAs (Nontrivial ℂ)

def vertices : D.supp.1.Vert ≃ D.toGlueData.quiver.1.Vert :=
  ⟨Subtype.val,fun v => ⟨v,D.full_support v⟩,fun _ => rfl,fun _ => rfl⟩

def arrows : D.supp.1.Edge ≃ D.toGlueData.quiver.1.Edge :=
  ⟨Subtype.val,fun e => ⟨e,D.full_support _,D.full_support _⟩,fun _ => rfl,fun _ => rfl⟩

abbrev LeftSide := D.S.Source ⊕ (Σ j,(D.blocks j).Source)
abbrev RightSide := Σ j,(D.blocks j).Sink

def parts : D.toGlueData.quiver.1.Vert ≃ D.LeftSide ⊕ D.RightSide where
  toFun
    | .inl i => .inl (.inl i)
    | .inr ⟨j,.inl s⟩ => .inl (.inr ⟨j,s⟩)
    | .inr ⟨j,.inr t⟩ => .inr ⟨j,t⟩
  invFun
    | .inl (.inl i) => .inl i
    | .inl (.inr ⟨j,s⟩) => .inr ⟨j,.inl s⟩
    | .inr ⟨j,t⟩ => .inr ⟨j,.inr t⟩
  left_inv := by rintro (i|⟨j,s|t⟩) <;> rfl
  right_inv := by rintro ((i|⟨j,s⟩)|⟨j,t⟩) <;> rfl

variable (A : D.Assignment)
abbrev model := gluedBlock D.blocks D.S.incidence (attachment A)

def toPair : D.toGlueData.quiver.1.Edge → Pair (linearSupport (D.model A))
  | .inl ⟨j,⟨⟨s,t⟩,h⟩⟩ => ⟨(.inr ⟨j,s⟩,⟨j,t⟩),
      (glued_arrow_support_iff D.blocks D.S.incidence (attachment A) _ _).mpr
        (GlueEdge.internal (B:=D.blocks) (R:=D.S.incidence) (attach:=attachment A)
          j s t ((retained_support_iff (D.T j).incidence s t).mpr h))⟩
  | .inr ⟨⟨i,j⟩,h⟩ => ⟨(.inl i,⟨j,attachment A i j h⟩),
      (glued_arrow_support_iff D.blocks D.S.incidence (attachment A) _ _).mpr (GlueEdge.attachment
        (B:=D.blocks) (R:=D.S.incidence) (attach:=attachment A) i j h)⟩

theorem pair_bijective : Function.Bijective (D.toPair A) := by
  constructor
  · rintro (⟨j,⟨⟨s,t⟩,h⟩⟩|⟨⟨i,j⟩,h⟩) (⟨k,⟨⟨v,w⟩,l⟩⟩|⟨⟨u,k⟩,l⟩) he
    · have hs : (Sigma.mk j s : Σ j,(D.blocks j).Source) = ⟨k,v⟩ :=
        Sum.inr.inj (congrArg (fun z => z.val.1) he)
      cases hs
      have ht : (Sigma.mk j t : D.RightSide) = ⟨j,w⟩ := congrArg (fun z => z.val.2) he
      cases ht
      rfl
    · cases (show (Sum.inr ⟨j,s⟩ : D.LeftSide) = .inl u from congrArg (fun z => z.val.1) he)
    · cases (show (Sum.inl i : D.LeftSide) = .inr ⟨k,v⟩ from congrArg (fun z => z.val.1) he)
    · have hi : i = u := Sum.inl.inj (congrArg (fun z => z.val.1) he)
      have hj : j = k := congrArg (fun z => z.val.2.1) he
      subst u k
      rfl
  · rintro ⟨⟨s,t⟩,h⟩
    cases (glued_arrow_support_iff D.blocks D.S.incidence (attachment A) s t).mp h with
    | internal j s t h' =>
      exact ⟨.inl ⟨j,⟨(s,t),(retained_support_iff (D.T j).incidence s t).mp h'⟩⟩,rfl⟩
    | attachment i j h' => exact ⟨.inr ⟨(i,j),h'⟩,rfl⟩

def Realizes : Prop :=
  (∀ i j (h : D.S.incidence i j), D.vertex ⟨(i,j),h⟩ = .inr (attachment A i j h)) ∧
  (∀ i j (h : D.S.incidence i j), D.color ⟨(i,j),h⟩ = (A.slot i j h).val.2)

/-- Identify every arrow of the induced support, with both endpoints and its color. -/
def supportIso (ha : D.Realizes A) : D.supp.Iso (quiver (actualColoring A)) where
  quiverIso := {
    vertexEquiv := D.vertices.trans D.parts
    arrowEquiv := D.arrows.trans (Equiv.ofBijective _ (D.pair_bijective A))
    map_source := by rintro ⟨(⟨j,a⟩|e),_⟩ <;> rfl
    map_target := by
      rintro ⟨(⟨j,a⟩|⟨⟨i,j⟩,h⟩),_⟩
      · rfl
      · change Sum.inr ⟨j,attachment A i j h⟩ = D.parts (.inr ⟨j,D.vertex ⟨(i,j),h⟩⟩)
        rw [ha.1 i j h]
        rfl }
  preserves_color := by
    rintro ⟨(⟨j,⟨⟨s,t⟩,h⟩⟩|⟨⟨i,j⟩,h⟩),_⟩
    · rfl
    · exact (ha.2 i j h).symm

theorem support_dimension (v : D.supp.1.Vert) :
    D.Glue.dimension v.val = Sum.elim
      (fun s => Module.finrank ℂ ((D.model A).Space s)) (fun _ => 1) (D.parts v.val) := by
  rcases v with ⟨i|⟨j,s|t⟩,_⟩
  · rfl
  · rfl
  · exact Module.finrank_self ℂ

def slotAt (j : D.S.Sink) (i : {i // D.S.incidence i j}) :
    (D.T j).Q.1.Vert × Fin 3 :=
  (D.vertex ⟨(i.val,j),i.property⟩,D.color ⟨(i.val,j),i.property⟩)

/-- Lemma 7.41. The injectivity requirements for the slots at each sink and the colors at each
source. -/
def Distinct : Prop :=
  (∀ j : D.S.Sink, Function.Injective (D.slotAt j)) ∧
  (∀ i : D.S.Source, Function.Injective (fun j : {j // D.S.incidence i j} =>
    D.color ⟨(i,j.val),j.property⟩))

def assignment (hd : D.Distinct) : D.Assignment where
  slot i j h := ⟨(D.attach i j h,D.color ⟨(i,j),h⟩),by
    apply ((D.T j).zs_vacant _ _).mp
    unfold attach
    rw [← D.vertex_eq]
    exact D.vacant ⟨(i,j),h⟩⟩
  distinctAtBlock := by
    intro j i k h
    apply hd.1 j
    unfold slotAt
    rw [D.vertex_eq,D.vertex_eq]
    exact congrArg (fun z : (D.T j).Slots => ((Sum.inr z.val.1 : (D.T j).Q.1.Vert),z.val.2)) h
  distinctAtConnector := hd.2

theorem realizes_assignment (hd : D.Distinct) : D.Realizes (D.assignment hd) :=
  ⟨fun i j h => D.vertex_eq ⟨(i,j),h⟩,fun _ _ _ => rfl⟩

/-- Lemma 7.41 (`lem:flow-stability`, p. 120), Claims 1(b) and 1(c), for arbitrary nonzero attachment maps, including one-line blocks. -/
theorem support_tree_and_coloring (hd : D.Distinct)
    (ht : ∀ j, (D.T j).ZS.SnkDim (D.T j).bipartition =
      (D.T j).ZS.SrcDim (D.T j).bipartition + 1) :
    D.supp.1.UnderG.IsTree ∧
    D.supp.1.UnderG.ProperEdgeColoring (fun e => D.supp.QCol e.arrow) := by
  let e := D.supportIso (D.assignment hd) (D.realizes_assignment hd)
  refine ⟨(under e).tree ?_,(under e).proper (actualColoring (D.assignment hd)) _
    (fun a => e.preserves_color a.arrow)⟩
  refine KroneckerGluedSupportTree.glued_nonzero_support_tree D.blocks D.S.incidence
    (attachment (D.assignment hd)) ?_ D.S.tree
  intro j
  let T := D.T j
  let : Nonempty T.Source := Fintype.card_pos_iff.mp (by
    rw [← T.zs_dimensions.2,ht]; exact Nat.succ_pos _)
  let i : T.Source := Classical.choice inferInstance
  let : Nonempty T.Sink :=
    ⟨(Classical.choice (Fintype.card_pos_iff.mp (show 0 < Fintype.card {t // T.incidence i t}
      by rw [T.three_neighbors]; decide))).val⟩
  exact retained_nonzero_support_tree T.incidence T.tree

end KroneckerManuscriptQuiverDefinitions.ZeroSumGlueData
