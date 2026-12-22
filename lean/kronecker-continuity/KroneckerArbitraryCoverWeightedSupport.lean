import KroneckerArbitraryCoverPointedIso
import KroneckerArbitraryCoverConnectedClasses

/-! Deck-class equality and weighted colored support isomorphisms on an
arbitrary universal cover. All maps act on actual vertices and arrows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerArbitraryCoverWeightedSupport
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerAbelianCover KroneckerTypedQuiverMaps
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportDeckRepresentationTransport
open KroneckerQuiverSupportEulerTransport KroneckerUniversalCoverWordIso
open KroneckerArbitraryCoverPointedIso KroneckerManuscriptWalkConnectivity
open KroneckerWeightedSupportDeckCriterion (SupportConnected)
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver} (p : Q.Covering K3)

structure WeightedIso (c : Equiv.Perm (Fin 3)) (d e : Q.Vert →₀ ℕ) where
  iso : TypedQuiverIso (supportQuiver Q.toTyped d) (supportQuiver Q.toTyped e)
  weight : ∀ v, e (iso.vertexEquiv v).val=d v.val
  side : ∀ v, p.vertex (iso.vertexEquiv v).val=p.vertex v.val
  color : ∀ a, c (p.edge (iso.arrowEquiv a).val)=c (p.edge a.val)

theorem weightedIso_related (hp : p.IsUniversal) (c : Equiv.Perm (Fin 3))
    (d e : Q.Vert →₀ ℕ) (hc : SupportConnected Q.toTyped d)
    (j : WeightedIso p c d e) :
    KroneckerManuscriptDeckClassRelation.Related p.toHom d e := by
  obtain ⟨r,hconn⟩ := hc
  obtain ⟨δ,hδ⟩ := deck_exists p hp r.val (j.iso.vertexEquiv r).val (j.side r).symm
  let f : QuiverMap (supportQuiver Q.toTyped d) Q.toTyped :=
    ⟨fun v => δ.iso.vertexEquiv v.val,fun a => δ.iso.arrowEquiv a.val,
      fun a => δ.iso.map_source a.val,fun a => δ.iso.map_target a.val⟩
  let g : QuiverMap (supportQuiver Q.toTyped d) Q.toTyped :=
    ⟨fun v => (j.iso.vertexEquiv v).val,fun a => (j.iso.arrowEquiv a).val,
      fun a => congrArg Subtype.val (j.iso.map_source a),
      fun a => congrArg Subtype.val (j.iso.map_target a)⟩
  have he : f=g := map_ext_at (coloring p) f g r hconn
    (fun a => (δ.arrow_over a.val).trans (c.injective (j.color a)).symm) hδ
  have hv (v : SupportVertex d) : δ.iso.vertexEquiv v.val=(j.iso.vertexEquiv v).val :=
    congrArg (fun k : QuiverMap (supportQuiver Q.toTyped d) Q.toTyped => k.vertex v) he
  refine ⟨δ,fun v => ?_⟩
  by_cases hd : v ∈ d.support
  · exact (congrArg e (hv ⟨v,hd⟩)).trans (j.weight ⟨v,hd⟩)
  · rw [Finsupp.notMem_support_iff.mp hd]
    by_contra hz
    let w : SupportVertex e := ⟨δ.iso.vertexEquiv v,Finsupp.mem_support_iff.mpr hz⟩
    obtain ⟨u,hu⟩ := j.iso.vertexEquiv.surjective w
    have hsame := δ.iso.vertexEquiv.injective ((hv u).trans (congrArg Subtype.val hu))
    exact hd (hsame ▸ u.property)

theorem related_weightedIso (c : Equiv.Perm (Fin 3)) (d e : Q.Vert →₀ ℕ)
    (h : KroneckerManuscriptDeckClassRelation.Related p.toHom d e) :
    Nonempty (WeightedIso p c d e) := by
  obtain ⟨δ,hδ⟩ := h
  have hd : pullDimension δ.iso e=d := by ext v; exact hδ v
  rw [←hd]
  refine ⟨⟨supportQuiverIso δ.iso e,?_,?_,?_⟩⟩
  · intro v; rfl
  · intro v; exact δ.vertex_over v.val
  · intro a; exact congrArg c (δ.arrow_over a.val)

theorem class_eq_iff_weightedIso (hp : p.IsUniversal) (c : Equiv.Perm (Fin 3))
    (d e : Q.Vert →₀ ℕ) (hc : SupportConnected Q.toTyped d) :
    Quiver.DeckClass p.toHom d=Quiver.DeckClass p.toHom e ↔
      Nonempty (WeightedIso p c d e) := by
  rw [KroneckerManuscriptDeckClassRelation.class_eq_iff]
  exact ⟨related_weightedIso p c d e,fun ⟨j⟩ => weightedIso_related p hp c d e hc j⟩

end KroneckerArbitraryCoverWeightedSupport
