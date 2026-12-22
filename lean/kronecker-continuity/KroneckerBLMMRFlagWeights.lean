import KroneckerBLMMRFlagOperators

/-!
# The signed weight of a single flag label

With the source order increasing and the sink order decreasing, the signed
skew contribution of an earlier label on the same side is one. Each later
label contributes minus one and each opposite label contributes minus m.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

abbrev Label := Bool × ℕ

def sign (t : Bool) : ℤ := if t then 1 else -1

def limit (t : Bool) (r s : ℕ) : ℕ := if t then r else s

def precedes (t : Bool) (i j : Label) : Prop :=
  if t then i.2 < j.2 else j.2 < i.2

private theorem no_self (t : Bool) (i : Label) : ¬ precedes t i i := by
  cases t <;> simp [precedes]

private def contribution (D : Form Label) (t : Bool) (i j : Label) : ℤ :=
  sign t * (D.entry i j - D.entry j i)

private theorem signed_row (D : Form Label) (t : Bool) (i : Label) (S : Finset Label) :
    sign t * D.z {i} S =
      D.m * (sign t * D.weight i) + ∑ j ∈ S, contribution D t i j := by
  simp only [Form.z, Form.degree, Form.skew, Form.B, Finset.sum_singleton, contribution]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

private theorem opposite (m r s : ℕ) (t : Bool) (i j : Label)
    (hi : i.1 = t) (hj : j.1 ≠ t) :
    contribution (kronecker m r s) t i j = -(m : ℤ) := by
  cases t <;> cases he : j.1 <;> simp [contribution, kronecker, sign, hi, he] at hj ⊢

private theorem earlier (m r s : ℕ) (t : Bool) (i j : Label)
    (hi : i.1 = t) (hj : j.1 = t) (hp : precedes t j i) :
    contribution (kronecker m r s) t i j = 1 := by
  cases t with
  | false =>
    have h : i.2 < j.2 := hp
    simp [contribution, kronecker, sign, hi, hj, h.le, not_le.mpr h]
  | true =>
    have h : j.2 < i.2 := hp
    simp [contribution, kronecker, sign, hi, hj, h.le, not_le.mpr h]

private theorem later (m r s : ℕ) (t : Bool) (i j : Label)
    (hi : i.1 = t) (hj : j.1 = t) (hp : precedes t i j) :
    contribution (kronecker m r s) t i j = -1 := by
  rw [← earlier m r s t j i hj hi hp]
  unfold contribution
  ring

private theorem sum_equal (S : Finset Label) (f : Label → ℤ) (c : ℤ)
    (h : ∀ j ∈ S, f j = c) : (∑ j ∈ S, f j) = (S.card : ℤ) * c := by
  calc
    _ = ∑ _j ∈ S, c := Finset.sum_congr rfl h
    _ = _ := by simp

/-- A is the subset of earlier labels present at this step. Every label to
the right is present, including in the case of a sparse ordered list. -/
theorem label_weight (m r s : ℕ) (t : Bool) (l : List Label) (front : Finset Label)
    (hc : front.card ≤ limit t r s) (hf : ∀ i ∈ front, i.1 ≠ t)
    (hl : ∀ i ∈ l, i.1 = t) (hs : l.Pairwise (precedes t))
    (left : List Label) (i : Label) (right : List Label)
    (he : l = left ++ i :: right) (A : Finset Label) (hA : A ⊆ left.toFinset) :
    sign t * (kronecker m r s).z {i} (front ∪ (A ∪ insert i right.toFinset)) =
      ((m * (limit t r s - front.card) : ℕ) : ℤ) + A.card - right.length := by
  subst l
  obtain ⟨_, htail, hcross⟩ := List.pairwise_append.mp hs
  obtain ⟨hafter, hright⟩ := List.pairwise_cons.mp htail
  have hi : i.1 = t := hl i (by simp)
  have hmem (j : Label) (hj : j ∈ A ∪ insert i right.toFinset) :
      j ∈ left ++ i :: right := by
    rcases Finset.mem_union.mp hj with ha | hb
    · exact List.mem_append.mpr (.inl (List.mem_toFinset.mp (hA ha)))
    · exact List.mem_append.mpr (.inr (by simpa using hb))
  have hfront : Disjoint front (A ∪ insert i right.toFinset) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hk
    exact hf j hj (hl j (hmem j hk))
  have hleft : Disjoint A (insert i right.toFinset) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hk
    exact no_self t j (hcross j (List.mem_toFinset.mp (hA hj)) j (by simpa using hk))
  have hn : i ∉ right.toFinset := by
    intro h
    exact no_self t i (hafter i (List.mem_toFinset.mp h))
  have hnd : right.Nodup := hright.imp (by
    intro j k hp heq
    subst k
    exact no_self t j hp)
  let D := kronecker m r s
  have hw : sign t * D.weight i = (limit t r s : ℤ) := by
    cases t <;> simp [D, kronecker, sign, limit, hi]
  have hF : (∑ j ∈ front, contribution D t i j) = (front.card : ℤ) * (-(m : ℤ)) :=
    sum_equal _ _ _ (fun j hj => opposite m r s t i j hi (hf j hj))
  have hL : (∑ j ∈ A, contribution D t i j) = (A.card : ℤ) * 1 := by
    apply sum_equal
    intro j hj
    have hj' := List.mem_toFinset.mp (hA hj)
    exact earlier m r s t i j hi (hl j (List.mem_append.mpr (.inl hj')))
      (hcross j hj' i (by simp))
  have hR : (∑ j ∈ right.toFinset, contribution D t i j) =
      (right.toFinset.card : ℤ) * (-1) := by
    apply sum_equal
    intro j hj
    have hj' := List.mem_toFinset.mp hj
    exact later m r s t i j hi (hl j (by simp [hj'])) (hafter j hj')
  have hI : contribution D t i i = 0 := by simp [contribution]
  change sign t * D.z {i} (front ∪ (A ∪ insert i right.toFinset)) = _
  rw [signed_row, hw, Finset.sum_union hfront, Finset.sum_union hleft,
    Finset.sum_insert hn, hF, hL, hI, hR, List.toFinset_card_of_nodup hnd,
    Nat.cast_mul, Nat.cast_sub hc, show D.m = (m : ℤ) from rfl]
  ring

end BLMMRPrimitive.Flags
