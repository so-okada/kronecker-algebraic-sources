import KroneckerArbitraryCoverWeightedSupport
import KroneckerArbitraryCoverEmbeddingFull

/-! Lemma 7.74 (`lem:cover-dimension-equivalence`, p. 157) for the two specified colored trees and their embeddings.
The equations for d and e are precisely extension of the positive weights by
zero outside the corresponding vertex images. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerArbitraryCoverDimensionEquivalence
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerAbelianCover KroneckerProperBipartiteQuiver KroneckerTypedQuiverMaps
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportDeckRepresentationTransport
open KroneckerQuiverPullbackComposition KroneckerFullImageQuiverEmbedding
open KroneckerArbitraryCoverTreeEmbedding KroneckerArbitraryCoverEmbeddingFull
open KroneckerArbitraryCoverWeightedSupport KroneckerUniversalCoverWordIso
open KroneckerUniversalCoverDeckTransport KroneckerManuscriptWalkConnectivity
open KroneckerArbitraryCoverConnectedClasses
open KroneckerWeightedSupportDeckCriterion (SupportConnected)
attribute [local instance] Classical.decEq Classical.propDecidable

variable {T S Q : Quiver}

def imageVertex (f : QuiverMap T.toTyped Q.toTyped) (d : Q.Vert →₀ ℕ)
    (ρ : T.Vert → ℕ) (hρ : ∀ v, 0<ρ v) (hd : ∀ v, d (f.vertex v)=ρ v)
    (v : T.Vert) : SupportVertex d :=
  ⟨f.vertex v,Finsupp.mem_support_iff.mpr (by rw [hd]; exact Nat.ne_of_gt (hρ v))⟩

theorem imageVertex_bijective (f : QuiverMap T.toTyped Q.toTyped)
    (hv : Function.Injective f.vertex) (d : Q.Vert →₀ ℕ)
    (ρ : T.Vert → ℕ) (hρ : ∀ v, 0<ρ v) (hd : ∀ v, d (f.vertex v)=ρ v)
    (hz : ∀ v, v ∉ Set.range f.vertex → d v=0) :
    Function.Bijective (imageVertex f d ρ hρ hd) := by
  constructor
  · intro u v h; exact hv (congrArg Subtype.val h)
  · intro v
    have hi : v.val ∈ Set.range f.vertex := by
      by_contra h
      exact Finsupp.mem_support_iff.mp v.property (hz v.val h)
    obtain ⟨u,hu⟩ := hi
    exact ⟨u,Subtype.ext hu⟩

def imageArrow (f : QuiverMap T.toTyped Q.toTyped) (d : Q.Vert →₀ ℕ)
    (ρ : T.Vert → ℕ) (hρ : ∀ v, 0<ρ v) (hd : ∀ v, d (f.vertex v)=ρ v)
    (a : T.Edge) : (supportQuiver Q.toTyped d).A :=
  ⟨f.arrow a,by rw [f.source]; exact (imageVertex f d ρ hρ hd (T.source a)).property,
    by rw [f.target]; exact (imageVertex f d ρ hρ hd (T.target a)).property⟩

def imageIso (f : QuiverMap T.toTyped Q.toTyped)
    (hv : Function.Injective f.vertex) (ha : Function.Injective f.arrow) (hf : FullOnImage f)
    (d : Q.Vert →₀ ℕ) (ρ : T.Vert → ℕ) (hρ : ∀ v, 0<ρ v)
    (hd : ∀ v, d (f.vertex v)=ρ v) (hz : ∀ v, v ∉ Set.range f.vertex → d v=0) :
    TypedQuiverIso T.toTyped (supportQuiver Q.toTyped d) where
  vertexEquiv := Equiv.ofBijective (imageVertex f d ρ hρ hd) (imageVertex_bijective f hv d ρ hρ hd hz)
  arrowEquiv := Equiv.ofBijective (imageArrow f d ρ hρ hd) (by
    constructor
    · intro a b h; exact ha (congrArg Subtype.val h)
    · intro a
      obtain ⟨u,hu⟩ := (imageVertex_bijective f hv d ρ hρ hd hz).2
        ⟨Q.source a.val,a.property.1⟩
      obtain ⟨v,hv'⟩ := (imageVertex_bijective f hv d ρ hρ hd hz).2
        ⟨Q.target a.val,a.property.2⟩
      obtain ⟨b,hb⟩ := hf a.val u v (congrArg Subtype.val hu).symm (congrArg Subtype.val hv').symm
      exact ⟨b,Subtype.ext hb⟩)
  map_source a := Subtype.ext (f.source a)
  map_target a := Subtype.ext (f.target a)

structure TreeIso (C : Coloring T.toTyped) (D : Coloring S.toTyped)
    (ρ : T.Vert → ℕ) (σ : S.Vert → ℕ) where
  iso : T.Iso S
  side : ∀ v, D.side (iso.vertexEquiv v)=C.side v
  color : ∀ a, D.color (iso.arrowEquiv a)=C.color a
  weight : ∀ v, σ (iso.vertexEquiv v)=ρ v

/-- Lemma 7.74. The dimension-class equivalence for arbitrary universal covers, color bijections
and the specified pair of embeddings. -/
theorem dimension_classes_iff (p : Q.Covering K3) (hp : p.IsUniversal)
    (c : Equiv.Perm (Fin 3)) (C : Coloring T.toTyped) (D : Coloring S.toTyped)
    (hT : T.underlyingGraph.IsTree) (hS : S.underlyingGraph.IsTree)
    (f : QuiverMap T.toTyped Q.toTyped) (g : QuiverMap S.toTyped Q.toTyped)
    (fv : Function.Injective f.vertex) (fa : Function.Injective f.arrow)
    (gv : Function.Injective g.vertex) (ga : Function.Injective g.arrow)
    (fs : ∀ v, (coloring p).side (f.vertex v)=C.side v)
    (gs : ∀ v, (coloring p).side (g.vertex v)=D.side v)
    (fc : ∀ a, c (p.edge (f.arrow a))=C.color a)
    (gc : ∀ a, c (p.edge (g.arrow a))=D.color a)
    (ρ : T.Vert → ℕ) (σ : S.Vert → ℕ) (hρ : ∀ v, 0<ρ v) (hσ : ∀ v, 0<σ v)
    (d e : Q.Vert →₀ ℕ) (hd : ∀ v, d (f.vertex v)=ρ v)
    (he : ∀ v, e (g.vertex v)=σ v)
    (dz : ∀ v, v ∉ Set.range f.vertex → d v=0)
    (ez : ∀ v, v ∉ Set.range g.vertex → e v=0) :
    Quiver.DeckClass p.toHom d=Quiver.DeckClass p.toHom e ↔ Nonempty (TreeIso C D ρ σ) := by
  let r : T.Vert := Classical.choice hT.choose_spec.connected.nonempty
  let s : S.Vert := Classical.choice hS.choose_spec.connected.nonempty
  have ff : FullOnImage f := embedding_full (recolor C c) hT p hp f fs
    (fun a => c.injective ((fc a).trans (c.apply_symm_apply (C.color a)).symm)) r
  have gf : FullOnImage g := embedding_full (recolor D c) hS p hp g gs
    (fun a => c.injective ((gc a).trans (c.apply_symm_apply (D.color a)).symm)) s
  let F := imageIso f fv fa ff d ρ hρ hd dz
  let G := imageIso g gv ga gf e σ hσ he ez
  have Fv (v : T.Vert) : (F.vertexEquiv v).val=f.vertex v := rfl
  have Gv (v : S.Vert) : (G.vertexEquiv v).val=g.vertex v := rfl
  have Fa (a : T.Edge) : (F.arrowEquiv a).val=f.arrow a := rfl
  have Ga (a : S.Edge) : (G.arrowEquiv a).val=g.arrow a := rfl
  have Fvi (v : SupportVertex d) : f.vertex (F.vertexEquiv.symm v)=v.val :=
    congrArg Subtype.val (F.vertexEquiv.apply_symm_apply v)
  have Gvi (v : SupportVertex e) : g.vertex (G.vertexEquiv.symm v)=v.val :=
    congrArg Subtype.val (G.vertexEquiv.apply_symm_apply v)
  have Fai (a : (supportQuiver Q.toTyped d).A) : f.arrow (F.arrowEquiv.symm a)=a.val :=
    congrArg Subtype.val (F.arrowEquiv.apply_symm_apply a)
  have Gai (a : (supportQuiver Q.toTyped e).A) : g.arrow (G.arrowEquiv.symm a)=a.val :=
    congrArg Subtype.val (G.arrowEquiv.apply_symm_apply a)
  have hconn : SupportConnected Q.toTyped d := by
    refine ⟨F.vertexEquiv r,fun v => ?_⟩
    obtain ⟨w⟩ := tree_walks hT r (F.vertexEquiv.symm v)
    have h := (isoMap F).walk w
    simpa only [isoMap,Equiv.apply_symm_apply] using Nonempty.intro h
  rw [class_eq_iff_weightedIso p hp c d e hconn]
  constructor
  · rintro ⟨j⟩
    let ψ := TypedQuiverIso.trans F (TypedQuiverIso.trans j.iso G.symm)
    have hv (v : T.Vert) : g.vertex (ψ.vertexEquiv v)=(j.iso.vertexEquiv (F.vertexEquiv v)).val := Gvi _
    have ha (a : T.Edge) : g.arrow (ψ.arrowEquiv a)=(j.iso.arrowEquiv (F.arrowEquiv a)).val := Gai _
    refine ⟨⟨ψ,?_,?_,?_⟩⟩
    · intro v
      rw [←gs,←fs,hv]
      exact (side_eq_iff p _ _).mpr (j.side (F.vertexEquiv v))
    · intro a
      rw [←gc,ha,j.color]
      exact fc a
    · intro v
      rw [←he,hv,j.weight]
      exact hd v
  · rintro ⟨j⟩
    let ψ := TypedQuiverIso.trans F.symm (TypedQuiverIso.trans j.iso G)
    have hv (v : SupportVertex d) : (ψ.vertexEquiv v).val=g.vertex (j.iso.vertexEquiv (F.vertexEquiv.symm v)) := rfl
    have ha (a : (supportQuiver Q.toTyped d).A) : (ψ.arrowEquiv a).val=g.arrow (j.iso.arrowEquiv (F.arrowEquiv.symm a)) := rfl
    refine ⟨⟨ψ,?_,?_,?_⟩⟩
    · intro v
      rw [hv,he,j.weight,←hd,Fvi]
    · intro v
      apply (side_eq_iff p _ _).mp
      rw [hv,gs,j.side,←fs,Fvi]
    · intro a
      rw [ha,gc,j.color,←fc,Fai]

end KroneckerArbitraryCoverDimensionEquivalence
