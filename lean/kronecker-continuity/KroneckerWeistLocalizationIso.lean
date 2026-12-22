import KroneckerRWGradedModuli
import KroneckerStableOrbitHomeomorphism

/-! A full embedding with positive vertex dimensions identifies a finite
quiver with the induced support of its image on the word cover. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeistLocalization
open KroneckerPublishedModuli KroneckerAbelianCover
open KroneckerFiniteSupportDeckRepresentationTransport
attribute [local instance] Classical.decEq Classical.propDecidable

def imageDim (D B : Datum) (v : D.V → (wordCover B).V) : (wordCover B).V →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm D.dimension).mapDomain v

structure WordImage (D B : Datum) (v : D.V → (wordCover B).V)
    (a : D.A → (wordCover B).A) : Prop where
  positive : ∀ x, 0 < D.dimension x
  vinj : Function.Injective v
  ainj : Function.Injective a
  source : ∀ e, (wordCover B).source (a e) = v (D.source e)
  target : ∀ e, (wordCover B).target (a e) = v (D.target e)
  full : ∀ (e : (wordCover B).A) (x y : D.V),
    (wordCover B).source e = v x → (wordCover B).target e = v y → ∃ b, a b = e
  weight : ∀ x, D.weight x = B.weight (v x).1

namespace WordImage

private abbrev underlying (P : Datum) : TypedQuiver :=
  ⟨P.V, P.A, P.source, P.target⟩

variable {D B : Datum} {v : D.V → (wordCover B).V} {a : D.A → (wordCover B).A}
    (H : WordImage D B v a)

include H

theorem dim (x : D.V) : imageDim D B v (v x) = D.dimension x :=
  Finsupp.mapDomain_apply_of_injective H.vinj (Finsupp.equivFunOnFinite.symm D.dimension) x

theorem mem (x : D.V) : v x ∈ (imageDim D B v).support :=
  Finsupp.mem_support_iff.mpr (by rw [H.dim]; exact (H.positive x).ne')

theorem preimage (z : (wordCover B).V) (hz : z ∈ (imageDim D B v).support) :
    ∃ x, v x = z := by
  rw [imageDim, Finsupp.mapDomain_support_of_injective H.vinj] at hz
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
  exact ⟨x, hx⟩

def vertices : D.V ≃ (coverDatum B (imageDim D B v)).V :=
  Equiv.ofBijective (fun x => ⟨v x, H.mem x⟩) (by
    constructor
    · intro x y h
      exact H.vinj (congrArg Subtype.val h)
    · intro z
      obtain ⟨x, hx⟩ := H.preimage z.val z.property
      exact ⟨x, Subtype.ext hx⟩)

def arrows : D.A ≃ (coverDatum B (imageDim D B v)).A :=
  Equiv.ofBijective (fun e => ⟨a e, by
    constructor
    · rw [H.source]
      exact H.mem _
    · rw [H.target]
      exact H.mem _⟩) (by
    constructor
    · intro e f h
      exact H.ainj (congrArg Subtype.val h)
    · intro b
      obtain ⟨x, hx⟩ := H.preimage _ b.property.1
      obtain ⟨y, hy⟩ := H.preimage _ b.property.2
      obtain ⟨e, he⟩ := H.full b.val x y hx.symm hy.symm
      exact ⟨e, Subtype.ext he⟩)

private def iso : TypedQuiverIso (underlying D) (underlying (coverDatum B (imageDim D B v))) where
  vertexEquiv := H.vertices
  arrowEquiv := H.arrows
  map_source e := Subtype.ext (H.source e)
  map_target e := Subtype.ext (H.target e)

/-- Relabel the actual stable orbit quotients, including their quotient topologies. -/
def homeo : canonical D ≃ₜ canonical (coverDatum B (imageDim D B v)) := by
  let E := coverDatum B (imageDim D B v)
  have h := @KroneckerStableOrbitHomeomorphism.orbitHomeomorph
    (underlying D) (underlying E) D.vertices D.arrows E.vertices E.arrows H.iso
    D.dimension (Finsupp.equivFunOnFinite.symm E.dimension) H.dim E.weight
  have hw : (fun x => E.weight (H.iso.vertexEquiv x)) = D.weight :=
    funext fun x => (H.weight x).symm
  rw [hw] at h
  exact h.symm

/-- The inverse preserves both projections to the word cover and pushes the
whole support dimension vector to the original finite dimension vector. -/
theorem inverse (d : (wordCover B).V →₀ ℕ) (hd : imageDim D B v = d) :
    ∃ (f : (coverDatum B d).V → D.V) (g : (coverDatum B d).A → D.A),
      (∀ x, v (f x) = x.val) ∧ (∀ e, a (g e) = e.val) ∧
      (∀ e, D.source (g e) = f ((coverDatum B d).source e)) ∧
      (∀ e, D.target (g e) = f ((coverDatum B d).target e)) ∧
      (Finsupp.equivFunOnFinite.symm (coverDatum B d).dimension).mapDomain f =
        Finsupp.equivFunOnFinite.symm D.dimension := by
  subst d
  let E := coverDatum B (imageDim D B v)
  have hV (x : E.V) : v (H.vertices.symm x) = x.val :=
    congrArg Subtype.val (H.vertices.apply_symm_apply x)
  have hA (e : E.A) : a (H.arrows.symm e) = e.val :=
    congrArg Subtype.val (H.arrows.apply_symm_apply e)
  refine ⟨H.vertices.symm, H.arrows.symm, hV, hA, ?_, ?_, ?_⟩
  · intro e
    apply H.vinj
    exact (H.source _).symm.trans ((congrArg (wordCover B).source (hA e)).trans (hV (E.source e)).symm)
  · intro e
    apply H.vinj
    exact (H.target _).symm.trans ((congrArg (wordCover B).target (hA e)).trans (hV (E.target e)).symm)
  · ext x
    have h := Finsupp.mapDomain_apply_of_injective H.vertices.symm.injective
      (Finsupp.equivFunOnFinite.symm E.dimension) (H.vertices x)
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (H.dim x)

end WordImage
end WeistLocalization
