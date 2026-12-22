import KroneckerUniversalCoverWordIso
import KroneckerQuiverPullbackComposition

/-! Conjugate deck transformations through the constructed cover isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerUniversalCoverDeckTransport
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerUniversalCoverWordIso KroneckerReducedColorWords KroneckerWordParity
open KroneckerBipartiteColorMoves KroneckerBipartiteCompleteColorFibers
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerQuiverPullbackComposition
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)

def vertexEquiv : Word ≃ Q.Vert := (wordIso p hp).vertexEquiv

theorem pull_apply (d : Q.Vert →₀ ℕ) (w : Word) :
    pullDimension (wordIso p hp) d w=d (vertexEquiv p hp w) :=
  pullDimension_apply _ _ _

theorem wordIso_side (w : Word) :
    (coloring p).side ((vertexEquiv p hp) w)=parity w :=
  KroneckerUniversalWordEvaluationQuiver.evaluation_side (coloring p) (complete p)
    (sourceVertex p) (sourceVertex_side p) w

theorem side_eq_iff (v w : Q.Vert) :
    (coloring p).side v=(coloring p).side w ↔ p.vertex v=p.vertex w := by
  change (if p.vertex v=true then 1 else 0)=(if p.vertex w=true then 1 else 0) ↔ _
  cases p.vertex v <;> cases p.vertex w <;> simp

theorem deck_side (δ : Quiver.Deck p.toHom) (v : Q.Vert) :
    (coloring p).side (δ.iso.vertexEquiv v)=(coloring p).side v :=
  (side_eq_iff p _ _).mpr (δ.vertex_over v)

theorem deck_move (δ : Quiver.Deck p.toHom) (c : Color) (v : Q.Vert) :
    δ.iso.vertexEquiv (move (coloring p) (complete p) c v) =
      move (coloring p) (complete p) c (δ.iso.vertexEquiv v) := by
  by_cases hs : (coloring p).side v=0
  · obtain ⟨a,ha,hc⟩ := (complete p).source v hs c
    have he : (coloring p).color (δ.iso.arrowEquiv a)=c := (δ.arrow_over a).trans hc
    have h1 := move_source (coloring p) (complete p) a
    have h2 := move_source (coloring p) (complete p) (δ.iso.arrowEquiv a)
    rw [hc,ha] at h1
    rw [he,δ.iso.map_source,δ.iso.map_target,ha] at h2
    rw [h1,h2]
  · have hs1 : (coloring p).side v=1 := by have := (coloring p).side_lt v; omega
    obtain ⟨a,ha,hc⟩ := (complete p).target v hs1 c
    have he : (coloring p).color (δ.iso.arrowEquiv a)=c := (δ.arrow_over a).trans hc
    have h1 := move_target (coloring p) (complete p) a
    have h2 := move_target (coloring p) (complete p) (δ.iso.arrowEquiv a)
    rw [hc,ha] at h1
    rw [he,δ.iso.map_source,δ.iso.map_target,ha] at h2
    rw [h1,h2]

theorem wordIso_toggle (c : Color) (w : Word) :
    (vertexEquiv p hp) (toggle c w) =
      move (coloring p) (complete p) c ((vertexEquiv p hp) w) :=
  KroneckerColorMoveWordEvaluation.eval_toggle _ _ _ _ _

def pullDeck (δ : Quiver.Deck p.toHom) : KroneckerCoverDeckTranslations.Deck where
  equiv := (vertexEquiv p hp).trans (δ.iso.vertexEquiv.trans (vertexEquiv p hp).symm)
  commutes c w := by
    apply (vertexEquiv p hp).injective
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,wordIso_toggle]
    rw [deck_move]
  preserves_parity w := by
    rw [←wordIso_side p hp,←wordIso_side p hp w]
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    exact deck_side p δ _

def pushDeck (g : KroneckerCoverDeckTranslations.Deck) : Quiver.Deck p.toHom where
  iso := TypedQuiverIso.trans (wordIso p hp).symm
    (TypedQuiverIso.trans (deckQuiverAuto g) (wordIso p hp))
  vertex_over v := by
    apply (side_eq_iff p _ _).mp
    change (coloring p).side ((vertexEquiv p hp) (g.equiv ((vertexEquiv p hp).symm v))) = _
    rw [wordIso_side,g.preserves_parity,←wordIso_side p hp,Equiv.apply_symm_apply]
  arrow_over a := by
    change p.edge ((wordIso p hp).arrowEquiv ((deckQuiverAuto g).arrowEquiv ((wordIso p hp).arrowEquiv.symm a)))=p.edge a
    rw [wordIso_color]
    change ((wordIso p hp).arrowEquiv.symm a).1=p.edge a
    exact (wordIso_color p hp ((wordIso p hp).arrowEquiv.symm a)).symm.trans
      (congrArg p.edge ((wordIso p hp).arrowEquiv.apply_symm_apply a))

theorem relation_iff (d e : Q.Vert →₀ ℕ) :
    (∃ δ : Quiver.Deck p.toHom, ∀ v, e (δ.iso.vertexEquiv v)=d v) ↔
      KroneckerDeckDimensionClasses.dimensionSetoid.r
        (pullDimension (wordIso p hp) d) (pullDimension (wordIso p hp) e) := by
  constructor
  · rintro ⟨δ,hδ⟩
    refine ⟨pullDeck p hp δ,?_⟩
    intro w
    calc
      pullDimension (wordIso p hp) e (pullDeck p hp δ w) =
          e (vertexEquiv p hp (pullDeck p hp δ w)) := pull_apply p hp e _
      _ = d (vertexEquiv p hp w) := by
        simp only [pullDeck,Equiv.trans_apply,Equiv.apply_symm_apply]
        exact hδ _
      _ = pullDimension (wordIso p hp) d w := (pull_apply p hp d w).symm
  · rintro ⟨g,hg⟩
    refine ⟨pushDeck p hp g,?_⟩
    intro v
    let w := (vertexEquiv p hp).symm v
    have h := (pull_apply p hp e (g w)).symm.trans ((hg w).trans (pull_apply p hp d w))
    change e (vertexEquiv p hp (g w))=d v
    exact h.trans (congrArg d ((vertexEquiv p hp).apply_symm_apply v))

end KroneckerUniversalCoverDeckTransport
