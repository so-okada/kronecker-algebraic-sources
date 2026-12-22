import KroneckerArbitraryCoverPointedIso

/-! Lemma 7.72 (`lem:cover-tree-embedding`, p. 155) for any universal cover, any compatible prescribed root and
any bijection of the base arrows with the three colors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerArbitraryCoverTreeEmbedding
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerAbelianCover KroneckerProperBipartiteQuiver KroneckerTypedQuiverMaps
open KroneckerUniversalCoverWordIso KroneckerUniversalCoverDeckTransport
open KroneckerManuscriptWalkConnectivity KroneckerArbitraryCoverPointedIso
open KroneckerOrientedTypedTreeLift KroneckerTypedTreeGraphBridge
attribute [local instance] Classical.decEq Classical.propDecidable

def recolor {T : Quiver} (C : Coloring T.toTyped) (c : Equiv.Perm (Fin 3)) :
    Coloring T.toTyped where
  side := C.side
  side_lt := C.side_lt
  color a := c.symm (C.color a)
  source_side := C.source_side
  target_side := C.target_side
  source_injective a b h hs := C.source_injective a b (c.symm.injective h) hs
  target_injective a b h ht := C.target_injective a b (c.symm.injective h) ht

/-- The arrow and vertex maps are both injective; the side equation means
preservation of the specified bipartitions, including when r is a sink. -/
theorem unique_embedding {T Q : Quiver} (C : Coloring T.toTyped)
    (hT : T.underlyingGraph.IsTree) (p : Q.Covering K3) (hp : p.IsUniversal)
    (c : Equiv.Perm (Fin 3)) (r : T.Vert) (v : Q.Vert)
    (hr : C.side r=(coloring p).side v) :
    ∃! f : QuiverMap T.toTyped Q.toTyped,
      Function.Injective f.vertex ∧ Function.Injective f.arrow ∧
      f.vertex r=v ∧
      (∀ x, (coloring p).side (f.vertex x)=C.side x) ∧
      (∀ a, c (p.edge (f.arrow a))=C.color a) := by
  let D := recolor C c
  have hforest := KroneckerManuscriptTreeReduced.reducedForest hT
  have htree := underlying_tree D hforest r (tree_walks hT r)
  let l := liftMap D hforest htree r
  let e := l.comp (isoMap (wordIso p hp))
  have heSide (x : T.Vert) : (coloring p).side (e.vertex x)=C.side x :=
    (wordIso_side p hp (l.vertex x)).trans (liftVertex_parity D hforest htree r x)
  obtain ⟨δ,hδ⟩ := deck_exists p hp (e.vertex r) v
    ((side_eq_iff p _ _).mp ((heSide r).trans hr))
  let f := e.comp (isoMap δ.iso)
  have hcolor (a : T.Edge) : c (p.edge (f.arrow a))=C.color a := by
    change c (p.edge (δ.iso.arrowEquiv ((wordIso p hp).arrowEquiv (l.arrow a))))=_
    rw [δ.arrow_over,wordIso_color]
    exact c.apply_symm_apply (C.color a)
  have hv : Function.Injective f.vertex := δ.iso.vertexEquiv.injective.comp
    ((wordIso p hp).vertexEquiv.injective.comp (liftVertex_injective D hforest htree r))
  have ha : Function.Injective f.arrow := δ.iso.arrowEquiv.injective.comp
    ((wordIso p hp).arrowEquiv.injective.comp (liftMap_arrow_injective D hforest htree r))
  have hs (x : T.Vert) : (coloring p).side (f.vertex x)=C.side x :=
    (deck_side p δ (e.vertex x)).trans (heSide x)
  refine ⟨f,⟨hv,ha,hδ,hs,hcolor⟩,?_⟩
  intro g hg
  apply map_ext_at (coloring p) g f r (tree_walks hT r)
  · intro a
    exact c.injective ((hg.2.2.2.2 a).trans (hcolor a).symm)
  · exact hg.2.2.1.trans hδ.symm

end KroneckerArbitraryCoverTreeEmbedding
