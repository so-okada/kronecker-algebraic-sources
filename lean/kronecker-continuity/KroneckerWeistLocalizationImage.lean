import KroneckerWeistLocalizationEmbedding
import KroneckerWeistLocalizationBasic
import KroneckerWeistLocalizationIso
import KroneckerWeistLocalizationPartition

/-! The word image of a terminal coloured support and the uniqueness
of its dimension vector up to left translation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli KroneckerSupportDimensionPushforward

variable {B D : Datum}

theorem image_valid (P : Painting B D) (hP : P.Valid) (hp : ∀ v, 0 < D.dimension v)
    (hc : Connected D) (n : D.V → FreeGroup B.A)
    (hn : ∀ e, n (D.target e) = n (D.source e) * FreeGroup.of (P.color e)) :
    WordImage D B (fun v => (P.side v,n v)) (fun e => (P.color e,n (D.source e))) := by
  have hi := labels_injective D hc P.color hP.hs hP.ht n hn
  refine ⟨hp,?_,?_,?_,?_,?_,hP.weight⟩
  · intro u v h
    exact hi (congrArg Prod.snd h)
  · intro e f h
    exact hP.hs (Prod.ext (hi (congrArg Prod.snd h)) (congrArg Prod.fst h))
  · intro e
    exact Prod.ext (hP.source e) rfl
  · intro e
    exact Prod.ext (hP.target e) (hn e).symm
  · intro e x y hs ht
    have he : e.2 = n x := congrArg Prod.snd hs
    have hxy : n y = e.2 * FreeGroup.of e.1 := (congrArg Prod.snd ht).symm
    rw [he] at hxy
    obtain ⟨a,ha,_,hc'⟩ := labels_full D hc P.color hP.hs hP.ht n hn x y e.1 hxy
    exact ⟨a,Prod.ext hc' ((congrArg n ha).trans he.symm)⟩

/-- On an occupied stable word support, the two word labels differ by
one constant left translation. Pushing the dimension along the lift
therefore recovers the same translation class. -/
theorem image_unique (P : Painting B D) (n : D.V → FreeGroup B.A)
    (hn : ∀ e, n (D.target e) = n (D.source e) * FreeGroup.of (P.color e))
    (q : Active B) (f : Lift P q) :
    Quotient.mk (translationSetoid B) (imageDim D B (fun v => (P.side v,n v))) = q.val := by
  let k (x : (top q).V) := n (f.v x) * x.val.2⁻¹
  have hk (e : (top q).A) : k ((top q).source e) = k ((top q).target e) := by
    unfold k
    rw [← f.source e, ← f.target e, hn (f.a e), f.color e]
    change n (D.source (f.a e)) * e.val.2⁻¹ =
      n (D.source (f.a e)) * FreeGroup.of e.val.1 * (e.val.2 * FreeGroup.of e.val.1)⁻¹
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  obtain ⟨g,hg⟩ : ∃ g, ∀ x, k x = g := by
    by_cases h : Nonempty (top q).V
    · obtain ⟨u⟩ := h
      exact ⟨k u,fun x => top_constant q k hk x u⟩
    · exact ⟨1,fun x => (h ⟨x⟩).elim⟩
  have hshift (x : (top q).V) : (P.side (f.v x), n (f.v x)) = shift B g x.val := by
    refine Prod.ext (f.side x) ?_
    change n (f.v x) = g * x.val.2
    rw [← hg x]
    exact (inv_mul_cancel_right _ _).symm
  symm
  refine (Quotient.out_eq q.val).symm.trans (Quotient.sound ⟨g,?_⟩)
  change shifted B g q.val.out = (dim D).mapDomain (fun v => (P.side v,n v))
  rw [← f.push, ← Finsupp.mapDomain_comp]
  refine (vector_push q.val.out (shift B g)).symm.trans ?_
  apply Finsupp.mapDomain_congr rfl
  intro x _
  exact (hshift x).symm

end WeistLocalization
