import KroneckerWeistLocalizationBasic
import KroneckerWeistLocalizationIso

/-! An embedding of a terminal support gives a lift for any representative
of its translation class. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeistLocalization.WordImage
open KroneckerPublishedModuli

private def move (B : Datum) (g : FreeGroup B.A) (e : (wordCover B).A) :
    (wordCover B).A := (e.1, g * e.2)

private theorem move_target (B : Datum) (g : FreeGroup B.A) (e : (wordCover B).A) :
    (wordCover B).target (move B g e) = shift B g ((wordCover B).target e) :=
  Prod.ext rfl (mul_assoc _ _ _)

private theorem unshift (B : Datum) (g : FreeGroup B.A) (x : (wordCover B).V) :
    shift B g⁻¹ (shift B g x) = x :=
  Prod.ext rfl (inv_mul_cancel_left g x.2)

variable {D B : Datum} {v : D.V → (wordCover B).V} {a : D.A → (wordCover B).A}
    (H : WordImage D B v a)

include H

theorem translate (g : FreeGroup B.A) :
    WordImage D B (shift B g ∘ v) (move B g ∘ a) where
  positive := H.positive
  vinj := (show Function.LeftInverse (shift B g⁻¹) (shift B g) from unshift B g).injective.comp H.vinj
  ainj := (show Function.LeftInverse (move B g⁻¹) (move B g) from
    fun e => Prod.ext rfl (inv_mul_cancel_left g e.2)).injective.comp H.ainj
  source e := congrArg (shift B g) (H.source e)
  target e := (move_target B g (a e)).trans (congrArg (shift B g) (H.target e))
  full e x y hs ht := by
    have h₁ : (wordCover B).source (move B g⁻¹ e) = v x :=
      (congrArg (shift B g⁻¹) hs).trans (unshift B g (v x))
    have h₂ : (wordCover B).target (move B g⁻¹ e) = v y :=
      (move_target B g⁻¹ e).trans ((congrArg (shift B g⁻¹) ht).trans (unshift B g (v y)))
    obtain ⟨b, hb⟩ := H.full _ _ _ h₁ h₂
    exact ⟨b, (congrArg (move B g) hb).trans (Prod.ext rfl (mul_inv_cancel_left g e.2))⟩
  weight := H.weight

theorem lift (P : Painting B D) (hs : ∀ x, (v x).1 = P.side x)
    (hc : ∀ e, (a e).1 = P.color e) (q : Active B)
    (hq : Quotient.mk (translationSetoid B) (imageDim D B v) = q.val) :
    Nonempty (Lift P q) := by
  obtain ⟨g, hg⟩ : ∃ g, shifted B g (imageDim D B v) = q.val.out :=
    Quotient.exact (hq.trans (Quotient.out_eq q.val).symm)
  have hd : imageDim D B (shift B g ∘ v) = q.val.out := by
    rw [imageDim, Finsupp.mapDomain_comp]
    exact hg
  obtain ⟨f, k, hf, hk, h₁, h₂, hp⟩ := (H.translate g).inverse _ hd
  refine ⟨⟨f, k, ?_, ?_, h₁, h₂, hp⟩⟩
  · intro x
    have he := congrArg Prod.fst (hf x)
    exact (hs (f x)).symm.trans he
  · intro e
    have he := congrArg Prod.fst (hk e)
    exact (hc (k e)).symm.trans he

end WeistLocalization.WordImage
