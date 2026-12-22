import KroneckerWeistLocalizationBasic
import KroneckerWeistLocalizationPotentials
import Mathlib.Order.Prod.Lex.Basic

/-! Descent for arbitrary graded supports of a positive dimension vector.
No nonemptiness assumption on the stable loci enters the argument. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Splitting an occupied vertex decreases the first coordinate. When
no vertex splits, a nonexact weighting must delete at least one arrow. -/
def measure (D : Datum) : ℕ ×ₗ ℕ :=
  toLex ((∑ v, D.dimension v) - Fintype.card D.V, Fintype.card D.A)

private theorem card_bound (D : Datum) (hp : ∀ v, 0 < D.dimension v) :
    Fintype.card D.V ≤ ∑ v, D.dimension v := by
  calc
    Fintype.card D.V = ∑ _v : D.V, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun v _ => hp v)

theorem child_positive (D : Datum) (w : D.A → ℤ) (i : Grade D w) :
    ∀ v, 0 < (child D w i).dimension v :=
  fun v => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp v.property)

theorem child_nonzero (D : Datum) (w : D.A → ℤ) (i : Grade D w) :
    Nonzero (child D w i) := by
  obtain ⟨v,hv,_⟩ := i.property.1.1
  intro h
  exact (child_positive D w i ⟨v,hv⟩).ne' (congrFun h ⟨v,hv⟩)

theorem child_acyclic (D : Datum) (h : Acyclic D) (w : D.A → ℤ) (i : Grade D w) :
    Acyclic (child D w i) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨fun x => r x.val.1, fun a => hr a.val.1⟩

private theorem projected_dim (D : Datum) (w : D.A → ℤ) (i : Grade D w) :
    (dim (child D w i)).mapDomain (fun v => v.val.1) = dim D :=
  (KroneckerSupportDimensionPushforward.vector_push i.val Prod.fst).trans
    (Finsupp.ext i.property.2)

theorem child_balanced (D : Datum) (hb : Balanced D) (w : D.A → ℤ) (i : Grade D w) :
    Balanced (child D w i) := by
  have he : ((dim (child D w i)).mapDomain (fun v => v.val.1)).sum
      (fun v n => D.weight v * (n : ℤ)) =
      (dim (child D w i)).sum (fun x n => D.weight x.val.1 * (n : ℤ)) :=
    Finsupp.sum_mapDomain_index (by intro v; simp) (by intro v a b; simp [mul_add])
  rw [projected_dim, Finsupp.sum_fintype _ _ (by intro v; simp),
    Finsupp.sum_fintype _ _ (by intro x; simp)] at he
  exact he.symm.trans hb

theorem child_total (D : Datum) (w : D.A → ℤ) (i : Grade D w) :
    (∑ x, (child D w i).dimension x) = ∑ v, D.dimension v := by
  have he : ((dim (child D w i)).mapDomain (fun v => v.val.1)).sum (fun _ n => n) =
      (dim (child D w i)).sum (fun _ n => n) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [projected_dim, Finsupp.sum_fintype _ _ (fun _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
  exact he.symm

theorem child_surjective (D : Datum) (hp : ∀ v, 0 < D.dimension v)
    (w : D.A → ℤ) (i : Grade D w) :
    Function.Surjective (fun x : (child D w i).V => x.val.1) := by
  intro v
  have hv : v ∈ (i.val.mapDomain Prod.fst).support := by
    rw [Finsupp.mem_support_iff, i.property.2 v]
    exact (hp v).ne'
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  exact ⟨⟨u,hu⟩,he⟩

/-- If each base vertex has a unique occupied lift, the forgetful
map on arrows is injective, including for parallel arrows. If it were
surjective, the degrees of the lifts would integrate the weighting. -/
private theorem fewer_arrows (D : Datum) (w : D.A → ℤ) (hw : ¬ Exact D w)
    (i : Grade D w) (hb : Function.Bijective (fun x : (child D w i).V => x.val.1)) :
    Fintype.card (child D w i).A < Fintype.card D.A := by
  let p := Equiv.ofBijective (fun x : (child D w i).V => x.val.1) hb
  let q := fun a : (child D w i).A => a.val.1
  apply Fintype.card_lt_of_injective_not_surjective q
  · intro a b h
    have hs : (child D w i).source a = (child D w i).source b :=
      hb.1 (congrArg D.source h)
    exact Subtype.ext (Prod.ext h (congrArg (fun x : (child D w i).V => x.val.2) hs))
  · intro hs
    apply hw
    refine ⟨fun v => (p.symm v).val.2, ?_⟩
    intro e
    obtain ⟨a,rfl⟩ := hs e
    have ht : p.symm (D.target (q a)) = (child D w i).target a :=
      p.symm_apply_apply ((child D w i).target a)
    have hu : p.symm (D.source (q a)) = (child D w i).source a :=
      p.symm_apply_apply ((child D w i).source a)
    let n := fun x : (child D w i).V => x.val.2
    exact (congrArg n ht).trans (congrArg (fun x => n x + w (q a)) hu.symm)

theorem decreases (D : Datum) (hp : ∀ v, 0 < D.dimension v)
    (w : D.A → ℤ) (hw : ¬ Exact D w) (i : Grade D w) :
    measure (child D w i) < measure D := by
  have hs := child_surjective D hp w i
  have hcard : Fintype.card D.V ≤ Fintype.card (child D w i).V :=
    Fintype.card_le_of_surjective _ hs
  have hbound := card_bound (child D w i) (child_positive D w i)
  have ht := child_total D w i
  unfold measure
  rw [Prod.Lex.toLex_lt_toLex]
  dsimp only
  rcases hcard.lt_or_eq with hlt | heq
  · left
    exact (show ∀ a b c d : ℕ, a < b → b ≤ c → c = d → c - b < d - a by omega)
      _ _ _ _ hlt hbound ht
  · refine Or.inr ⟨congrArg₂ Nat.sub ht heq.symm, fewer_arrows D w hw i ?_⟩
    exact ⟨hs.injective_of_finite (Fintype.equivOfCardEq heq.symm), hs⟩

end WeistLocalization
