import KroneckerManuscriptWalkConnectivity
import KroneckerUniversalWeightedSupportCriterion

/-! Lemma 7.73 (`lem:cover-deck-transitivity`, p. 156): pointed isomorphisms and deck transformations for two
arbitrary universal coverings, with equality over the base on vertices and arrows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerArbitraryCoverPointedIso
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerAbelianCover KroneckerTypedQuiverMaps KroneckerProperBipartiteQuiver
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerQuiverPullbackComposition
open KroneckerUniversalCoverWordIso KroneckerUniversalCoverDeckTransport
open KroneckerReducedColorWords KroneckerWordParity KroneckerManuscriptWalkConnectivity
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Agreement propagates along a typed walk using the actual arrow fibers. -/
theorem map_walk_agreement {P R : TypedQuiver} (C : Coloring R)
    (f g : QuiverMap P R) (hc : ∀ a, C.color (f.arrow a)=C.color (g.arrow a))
    {u v : P.V} (w : LabeledWalk P.source P.target u v)
    (h : f.vertex u=g.vertex u) : f.vertex v=g.vertex v := by
  induction w with
  | nil => exact h
  | forward a w ih =>
    apply ih
    have he := C.source_injective (f.arrow a) (g.arrow a) (hc a)
      ((f.source a).trans (h.trans (g.source a).symm))
    exact (f.target a).symm.trans ((congrArg R.target he).trans (g.target a))
  | backward a w ih =>
    apply ih
    have he := C.target_injective (f.arrow a) (g.arrow a) (hc a)
      ((f.target a).trans (h.trans (g.target a).symm))
    exact (f.source a).symm.trans ((congrArg R.source he).trans (g.source a))

theorem map_ext_at {P R : TypedQuiver} (C : Coloring R)
    (f g : QuiverMap P R) (r : P.V)
    (hconn : ∀ v, Nonempty (LabeledWalk P.source P.target r v))
    (hc : ∀ a, C.color (f.arrow a)=C.color (g.arrow a))
    (hr : f.vertex r=g.vertex r) : f=g := by
  have hv : f.vertex=g.vertex := funext (fun v => by
    obtain ⟨w⟩ := hconn v
    exact map_walk_agreement C f g hc w hr)
  have ha : f.arrow=g.arrow := by
    funext a
    apply C.source_injective _ _ (hc a)
    rw [f.source,g.source,hv]
  cases f; cases g; cases hv; cases ha; rfl

theorem iso_ext {P R : TypedQuiver} {f g : TypedQuiverIso P R}
    (hv : ∀ v, f.vertexEquiv v=g.vertexEquiv v)
    (ha : ∀ a, f.arrowEquiv a=g.arrowEquiv a) : f=g := by
  have h1 := Equiv.ext hv
  have h2 := Equiv.ext ha
  cases f; cases g; cases h1; cases h2; rfl

theorem word_base {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal) (w : Word) :
    p.vertex ((wordIso p hp).vertexEquiv w)=decide (parity w=1) := by
  have hs := wordIso_side p hp w
  change (if p.vertex ((wordIso p hp).vertexEquiv w)=true then 1 else 0)=parity w at hs
  cases h : p.vertex ((wordIso p hp).vertexEquiv w) <;> simp [h] at hs <;> simp [←hs]

/-- A base-preserving isomorphism before adjusting the chosen root. -/
def comparison {Q R : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)
    (q : R.Covering K3) (hq : q.IsUniversal) : Q.Iso R :=
  TypedQuiverIso.trans (wordIso p hp).symm (wordIso q hq)

theorem comparison_vertex {Q R : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)
    (q : R.Covering K3) (hq : q.IsUniversal) (v : Q.Vert) :
    q.vertex ((comparison p hp q hq).vertexEquiv v)=p.vertex v := by
  change q.vertex ((wordIso q hq).vertexEquiv ((wordIso p hp).vertexEquiv.symm v))=_
  rw [word_base,←word_base p hp,Equiv.apply_symm_apply]

theorem comparison_arrow {Q R : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)
    (q : R.Covering K3) (hq : q.IsUniversal) (a : Q.Edge) :
    q.edge ((comparison p hp q hq).arrowEquiv a)=p.edge a := by
  change q.edge ((wordIso q hq).arrowEquiv ((wordIso p hp).arrowEquiv.symm a))=_
  rw [wordIso_color]
  exact (wordIso_color p hp ((wordIso p hp).arrowEquiv.symm a)).symm.trans
    (congrArg p.edge ((wordIso p hp).arrowEquiv.apply_symm_apply a))

theorem deck_exists {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)
    (u v : Q.Vert) (huv : p.vertex u=p.vertex v) :
    ∃ δ : Quiver.Deck p.toHom, δ.iso.vertexEquiv u=v := by
  have he := (side_eq_iff p u v).mpr huv
  have hpar : parity ((vertexEquiv p hp).symm u)=parity ((vertexEquiv p hp).symm v) := by
    rw [←wordIso_side p hp,←wordIso_side p hp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact he
  obtain ⟨g,hg⟩ := KroneckerCoverDeckTranslations.deck_transitive_same_parity hpar
  refine ⟨pushDeck p hp g,?_⟩
  change (vertexEquiv p hp) (g ((vertexEquiv p hp).symm u))=v
  rw [hg,Equiv.apply_symm_apply]

/-- Lemma 7.73 (`lem:cover-deck-transitivity`, p. 156), Claim 1, with both coverings and both chosen vertices explicit. -/
theorem pointed_isomorphism {Q R : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)
    (q : R.Covering K3) (hq : q.IsUniversal) (u : Q.Vert) (v : R.Vert)
    (huv : p.vertex u=q.vertex v) :
    ∃! f : Q.Iso R, f.vertexEquiv u=v ∧
      (∀ x, q.vertex (f.vertexEquiv x)=p.vertex x) ∧
      (∀ a, q.edge (f.arrowEquiv a)=p.edge a) := by
  let e := comparison p hp q hq
  obtain ⟨δ,hδ⟩ := deck_exists q hq (e.vertexEquiv u) v
    ((comparison_vertex p hp q hq u).trans huv)
  let f := TypedQuiverIso.trans e δ.iso
  have hv : ∀ x, q.vertex (f.vertexEquiv x)=p.vertex x := fun x =>
    (δ.vertex_over _).trans (comparison_vertex p hp q hq x)
  have ha : ∀ a, q.edge (f.arrowEquiv a)=p.edge a := fun a =>
    (δ.arrow_over _).trans (comparison_arrow p hp q hq a)
  refine ⟨f,⟨hδ,hv,ha⟩,?_⟩
  intro g hg
  have he := map_ext_at (coloring q) (isoMap g) (isoMap f) u
    (tree_walks hp u) (fun a => (hg.2.2 a).trans (ha a).symm) (hg.1.trans hδ.symm)
  apply iso_ext
  · intro x; exact congrArg (fun h : QuiverMap Q.toTyped R.toTyped => h.vertex x) he
  · intro a; exact congrArg (fun h : QuiverMap Q.toTyped R.toTyped => h.arrow a) he

/-- Lemma 7.73 (`lem:cover-deck-transitivity`, p. 156), Claim 2 for the actual deck group of the specified cover. -/
theorem unique_deck {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)
    (u v : Q.Vert) (huv : p.vertex u=p.vertex v) :
    ∃! δ : Quiver.Deck p.toHom, δ.iso.vertexEquiv u=v := by
  obtain ⟨f,hf,hunique⟩ := pointed_isomorphism p hp p hp u v huv
  refine ⟨⟨f,hf.2.1,hf.2.2⟩,hf.1,?_⟩
  intro δ hδ
  have he := hunique δ.iso ⟨hδ,δ.vertex_over,δ.arrow_over⟩
  cases δ
  cases he
  rfl

end KroneckerArbitraryCoverPointedIso
