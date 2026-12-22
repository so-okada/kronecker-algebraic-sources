import KroneckerGluedSupportGraph

/-!
# Proper coloring of the glued graph

Manuscript references include Lemma 7.41.
-/

set_option autoImplicit false
namespace KroneckerGluedProperColoring
open KroneckerLinearCoverBlocks KroneckerRetainedBlockSupport KroneckerProperColoredReflection
open KroneckerGluedSupportGraph

/-- Slot injectivity permits equal colors at different sinks and different
colors at the same sink. No proper coloring of the skeleton's block nodes is assumed. -/
structure GluingColors {I J : Type} (B : J → LinearCoverBlock) (R : I → J → Prop)
    (attach : ∀ i j,R i j → (B j).Sink) (C : ∀ j,ProperColoring (linearSupport (B j))) where
  color : ∀ i j,R i j → Fin 3
  connectorProper : ∀ i,Function.Injective (fun j : {j // R i j} => color i j.1 j.2)
  slotInjective : ∀ j,Function.Injective
    (fun i : {i // R i j} => (attach i.1 j i.2,color i.1 j i.2))
  vacant : ∀ i j (h : R i j) s (hs : linearSupport (B j) s (attach i j h)),
    (C j).color s (attach i j h) hs≠color i j h

noncomputable def gluedColor {I J : Type}
    (B : J → LinearCoverBlock) (R : I → J → Prop) (attach : ∀ i j,R i j → (B j).Sink)
    (C : ∀ j,ProperColoring (linearSupport (B j))) (D : GluingColors B R attach C) :
    ∀ s t,GlueEdge B R attach s t → Fin 3 := by
  rintro (i | ⟨j,s⟩) ⟨k,t⟩ h
  · exact D.color i k (Classical.choose ((glue_edge_connector_iff B R attach i k t).mp h))
  · have he : j=k := by
      by_contra hn
      exact glue_edge_internal_other B R attach hn s t h
    subst k
    exact (C j).color s t ((glue_edge_internal_iff B R attach j s t).mp h)



/-- Lemma 7.41 (`lem:flow-stability`, p. 120), Claim 1(c), at a source. The connector hypothesis gives distinct
colors at a new source; block properness gives distinct colors at an internal source. -/
theorem glued_color_source_injective {I J : Type}
    (B : J → LinearCoverBlock) (R : I → J → Prop) (attach : ∀ i j,R i j → (B j).Sink)
    (C : ∀ j,ProperColoring (linearSupport (B j))) (D : GluingColors B R attach C)
    (s : I ⊕ (Σ j,(B j).Source)) :
    Function.Injective (fun t : {t // GlueEdge B R attach s t} =>
      gluedColor B R attach C D s t.1 t.2) := by
  rintro ⟨⟨j,t⟩,ht⟩ ⟨⟨k,u⟩,hu⟩ he
  cases s with
  | inl i =>
    obtain ⟨hij,htj⟩ := (glue_edge_connector_iff B R attach i j t).mp ht
    obtain ⟨hik,huk⟩ := (glue_edge_connector_iff B R attach i k u).mp hu
    subst t
    subst u
    change D.color i j hij=D.color i k hik at he
    have hjk := D.connectorProper i (a₁:=⟨j,hij⟩) (a₂:=⟨k,hik⟩) he
    have hval : j=k := congrArg (fun q : {q // R i q} => q.1) hjk
    subst k
    rfl
  | inr p =>
    rcases p with ⟨l,s⟩
    have hj : l=j := by
      by_contra h
      exact glue_edge_internal_other B R attach h s t ht
    have hk : l=k := by
      by_contra h
      exact glue_edge_internal_other B R attach h s u hu
    subst j
    subst k
    have ht' := (glue_edge_internal_iff B R attach l s t).mp ht
    have hu' := (glue_edge_internal_iff B R attach l s u).mp hu
    change (C l).color s t ht'=(C l).color s u hu' at he
    have htu := (C l).at_source s (a₁:=⟨t,ht'⟩) (a₂:=⟨u,hu'⟩) he
    have hval : t=u := congrArg (fun q : {q // linearSupport (B l) s q} => q.1) htu
    subst u
    rfl

/-- Lemma 7.41 (`lem:flow-stability`, p. 120), Claim 1(c), at a block sink. In the proof, `v` is a source
vertex, `i` is its block index, and `v'` is the target slot vertex. Two added
arrows use slot injectivity; an added and an internal arrow use vacancy; two
internal arrows use the proper coloring of the block. -/
theorem glued_color_sink_injective {I J : Type}
    (B : J → LinearCoverBlock) (R : I → J → Prop) (attach : ∀ i j,R i j → (B j).Sink)
    (C : ∀ j,ProperColoring (linearSupport (B j))) (D : GluingColors B R attach C)
    (t : Σ j,(B j).Sink) :
    Function.Injective (fun s : {s // GlueEdge B R attach s t} =>
      gluedColor B R attach C D s.1 t s.2) := by
  rcases t with ⟨i,v'⟩
  rintro ⟨s,hs⟩ ⟨u,hu⟩ he
  cases s with
  | inl v => cases u with
    | inl w =>
      obtain ⟨hij,ht⟩ := (glue_edge_connector_iff B R attach v i v').mp hs
      obtain ⟨hkj,hut⟩ := (glue_edge_connector_iff B R attach w i v').mp hu
      have hc : D.color v i hij=D.color w i hkj := he
      have hi := D.slotInjective i (a₁:=⟨v,hij⟩) (a₂:=⟨w,hkj⟩)
        (Prod.ext (ht.trans hut.symm) hc)
      have hik : v=w := congrArg (fun q : {q // R q i} => q.1) hi
      subst w
      rfl
    | inr p =>
      rcases p with ⟨w,u⟩
      have hk : w=i := by
        by_contra h
        exact glue_edge_internal_other B R attach h u v' hu
      subst w
      obtain ⟨hij,ht⟩ := (glue_edge_connector_iff B R attach v i v').mp hs
      subst v'
      have hu' := (glue_edge_internal_iff B R attach i u (attach v i hij)).mp hu
      have hc : D.color v i hij=(C i).color u (attach v i hij) hu' := he
      exact False.elim (D.vacant v i hij u hu' hc.symm)
  | inr p =>
    rcases p with ⟨w,s⟩
    have hk : w=i := by
      by_contra h
      exact glue_edge_internal_other B R attach h s v' hs
    subst w
    cases u with
    | inl v =>
      obtain ⟨hij,ht⟩ := (glue_edge_connector_iff B R attach v i v').mp hu
      subst v'
      have hs' := (glue_edge_internal_iff B R attach i s (attach v i hij)).mp hs
      have hc : (C i).color s (attach v i hij) hs'=D.color v i hij := he
      exact False.elim (D.vacant v i hij s hs' hc)
    | inr p =>
      rcases p with ⟨w,u⟩
      have hk : w=i := by
        by_contra h
        exact glue_edge_internal_other B R attach h u v' hu
      subst w
      have hs' := (glue_edge_internal_iff B R attach i s v').mp hs
      have hu' := (glue_edge_internal_iff B R attach i u v').mp hu
      have hc : (C i).color s v' hs'=(C i).color u v' hu' := he
      have hsu := (C i).at_sink v' (a₁:=⟨s,hs'⟩) (a₂:=⟨u,hu'⟩) hc
      have hval : s=u := congrArg (fun q : {q // linearSupport (B i) q v'} => q.1) hsu
      subst u
      rfl

noncomputable def gluedProperColoring {I J : Type}
    (B : J → LinearCoverBlock) (R : I → J → Prop) (attach : ∀ i j,R i j → (B j).Sink)
    (C : ∀ j,ProperColoring (linearSupport (B j))) (D : GluingColors B R attach C) :
    ProperColoring (GlueEdge B R attach) where
  color := gluedColor B R attach C D
  at_source := glued_color_source_injective B R attach C D
  at_sink := glued_color_sink_injective B R attach C D

noncomputable def gluedLinearColoring {I J : Type} [Fintype I] [Fintype J]
    (B : J → LinearCoverBlock) (R : I → J → Prop) (attach : ∀ i j,R i j → (B j).Sink)
    (C : ∀ j,ProperColoring (linearSupport (B j))) (D : GluingColors B R attach C) :
    ProperColoring (linearSupport (KroneckerGluedLinearRepresentation.gluedBlock B R attach)) := by
  have he : linearSupport (KroneckerGluedLinearRepresentation.gluedBlock B R attach)=
      GlueEdge B R attach := by
    funext s t
    exact propext (glued_arrow_support_iff B R attach s t)
  rw [he]
  exact gluedProperColoring B R attach C D

end KroneckerGluedProperColoring
