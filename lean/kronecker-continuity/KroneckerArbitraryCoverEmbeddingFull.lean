import KroneckerArbitraryCoverTreeEmbedding

/-! Every properly colored tree embedded into a universal cover is full on
its vertex image. This is proved for the specified embedding, not just one lift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerArbitraryCoverEmbeddingFull
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerAbelianCover KroneckerProperBipartiteQuiver KroneckerTypedQuiverMaps
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerQuiverPullbackComposition
open KroneckerUniversalCoverWordIso KroneckerUniversalCoverDeckTransport
open KroneckerManuscriptWalkConnectivity KroneckerArbitraryCoverPointedIso
open KroneckerOrientedTypedTreeLift KroneckerTypedTreeGraphBridge
open KroneckerFullImageQuiverEmbedding KroneckerUniversalConnectedMapDeck
attribute [local instance] Classical.decEq Classical.propDecidable

theorem full_comp_iso {P Q R : TypedQuiver} (f : QuiverMap P Q)
    (hf : FullOnImage f) (e : TypedQuiverIso Q R) : FullOnImage (f.comp (isoMap e)) := by
  intro a u v hs ht
  have hs' : Q.source (e.arrowEquiv.symm a)=f.vertex u := by
    apply e.vertexEquiv.injective
    rw [←e.map_source,Equiv.apply_symm_apply]
    exact hs
  have ht' : Q.target (e.arrowEquiv.symm a)=f.vertex v := by
    apply e.vertexEquiv.injective
    rw [←e.map_target,Equiv.apply_symm_apply]
    exact ht
  obtain ⟨b,hb⟩ := hf (e.arrowEquiv.symm a) u v hs' ht'
  refine ⟨b,?_⟩
  change e.arrowEquiv (f.arrow b)=a
  rw [hb,Equiv.apply_symm_apply]

theorem embedding_full {T Q : Quiver} (C : Coloring T.toTyped)
    (hT : T.underlyingGraph.IsTree) (p : Q.Covering K3) (hp : p.IsUniversal)
    (f : QuiverMap T.toTyped Q.toTyped)
    (hs : ∀ v, (coloring p).side (f.vertex v)=C.side v)
    (hc : ∀ a, p.edge (f.arrow a)=C.color a) (r : T.Vert) : FullOnImage f := by
  have hforest := KroneckerManuscriptTreeReduced.reducedForest hT
  have htree := underlying_tree C hforest r (tree_walks hT r)
  let l := liftMap C hforest htree r
  let g := f.comp (isoMap (wordIso p hp).symm)
  have hgSide (v : T.Vert) : KroneckerWordParity.parity (g.vertex v)=C.side v := by
    have h := wordIso_side p hp (g.vertex v)
    change (coloring p).side ((wordIso p hp).vertexEquiv
      ((wordIso p hp).vertexEquiv.symm (f.vertex v)))=_ at h
    rw [Equiv.apply_symm_apply,hs] at h
    exact h.symm
  have hgColor (a : T.Edge) : (g.arrow a).1=C.color a := by
    have h := wordIso_color p hp (g.arrow a)
    change p.edge ((wordIso p hp).arrowEquiv
      ((wordIso p hp).arrowEquiv.symm (f.arrow a)))=_ at h
    rw [Equiv.apply_symm_apply,hc] at h
    exact h.symm
  obtain ⟨δ,hδ,_⟩ := connected_maps_deck T.toTyped l g r (tree_walks hT r)
    ((liftVertex_parity C hforest htree r r).trans (hgSide r).symm)
    (fun a => (hgColor a).symm)
  let e := TypedQuiverIso.trans (deckQuiverAuto δ) (wordIso p hp)
  have he : l.comp (isoMap e)=f := by
    have hv : (l.comp (isoMap e)).vertex=f.vertex := by
      funext v
      change (wordIso p hp).vertexEquiv (δ (l.vertex v))=f.vertex v
      rw [hδ.1]
      exact (wordIso p hp).vertexEquiv.apply_symm_apply _
    have ha : (l.comp (isoMap e)).arrow=f.arrow := by
      funext a
      change (wordIso p hp).arrowEquiv ((deckQuiverAuto δ).arrowEquiv (l.arrow a))=f.arrow a
      rw [hδ.2]
      exact (wordIso p hp).arrowEquiv.apply_symm_apply _
    generalize h : l.comp (isoMap e)=z at hv ha ⊢
    cases z; cases f; cases hv; cases ha; rfl
  rw [←he]
  exact full_comp_iso l (KroneckerOrientedTreeLiftFullness.lift_full C hforest htree r) e

end KroneckerArbitraryCoverEmbeddingFull
