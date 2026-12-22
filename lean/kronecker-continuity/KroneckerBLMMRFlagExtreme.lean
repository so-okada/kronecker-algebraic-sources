import KroneckerBLMMRFlagStart
import KroneckerBLMMRFlagTimes

/-!
# The two extreme chamber orders

At the initial parameter all sink singletons precede all source
singletons. At the final parameter every disjoint positive-negative
pair is in the order required by the determinant cut.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

def Decreasing (L : Finset Label) (w : Label → ℚ) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i.2 < j.2 → w j < w i

theorem crossing_of_rate {L S T : Finset Label} {w : Label → ℚ}
    (hs : S ∈ family L) (ht : T ∈ family L) (hd : Disjoint S T)
    (hr : rate T < rate S) (hg : Generic L w) :
    ∃ c ∈ times L w, slope w c S = slope w c T := by
  let c := (mean w T - mean w S) / (rate S - rate T)
  have he : c * (rate S - rate T) = mean w T - mean w S :=
    div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  have heq : slope w c S = slope w c T := by
    unfold slope
    rw [mul_sub] at he
    linarith only [he]
  exact ⟨c, (mem_times hg).mpr ⟨S, T, hs, ht, hd, heq⟩, heq⟩

private theorem singleton_rate (i : Label) :
    rate {i} = if i.1 then 1 else 0 := by
  cases hi : i.1 with
  | false =>
    have hp : part true {i} = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj', h⟩ := Finset.mem_filter.mp hj
      have he : j = i := Finset.mem_singleton.mp hj'
      subst j
      exact Bool.false_ne_true (hi.symm.trans h)
    simp [rate, size, hp]
  | true =>
    have hp : part true {i} = {i} := by
      ext j
      rw [part, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.left, fun he => ⟨he, he.symm ▸ hi⟩⟩
    simp [rate, size, hp]

theorem singleton_order {L : Finset Label} {w : Label → ℚ} {l k : List Label} {x : ℚ}
    (hl : Arm false L l) (hk : Arm true L k) (hw : Decreasing L w)
    (hx : ∀ c ∈ times L w, x < c) (hg : Generic L w) :
    InOrder (slope w x) ((singles l).reverse ++ singles k) := by
  have same (i j : Label) (hi : i ∈ L) (hj : j ∈ L)
      (he : i.1 = j.1) (hij : i.2 < j.2) : slope w x {j} < slope w x {i} := by
    have h := hw i hi j hj he hij
    simp only [slope, mean, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one, singleton_rate, he]
    linarith only [h]
  unfold InOrder singles
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine hl.order.imp_of_mem ?_
    intro i j hi hj hij _
    obtain ⟨hi', hif⟩ := (hl.labels i).mp hi
    obtain ⟨hj', hjf⟩ := (hl.labels j).mp hj
    exact same j i hj' hi' (hjf.trans hif.symm) hij
  · rw [List.pairwise_map]
    refine hk.order.imp_of_mem ?_
    intro i j hi hj hij _
    obtain ⟨hi', hit⟩ := (hk.labels i).mp hi
    obtain ⟨hj', hjt⟩ := (hk.labels j).mp hj
    exact same i j hi' hj' (hit.trans hjt.symm) hij
  · intro S hs T ht hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hi', hif⟩ := (hl.labels i).mp hi
    obtain ⟨hj', hjt⟩ := (hk.labels j).mp hj
    have hs' : {i} ∈ family L :=
      mem_family.mpr ⟨Finset.singleton_subset_iff.mpr hi', Finset.singleton_nonempty i⟩
    have ht' : {j} ∈ family L :=
      mem_family.mpr ⟨Finset.singleton_subset_iff.mpr hj', Finset.singleton_nonempty j⟩
    have hr : rate {i} < rate {j} := by simp [singleton_rate, hif, hjt]
    obtain ⟨c, hc, he⟩ := crossing_of_rate ht' hs' hd.symm hr hg
    exact (slope_turn (hx c hc) (show c < c + 1 by linarith) he hr).1

theorem positive_before_negative {L S T : Finset Label} {w : Label → ℚ}
    {m r s : ℕ} {y : ℚ} (hs : S ∈ family L) (ht : T ∈ family L)
    (hd : Disjoint S T) (hp : 0 < (kronecker m r s).degree S)
    (hn : (kronecker m r s).degree T < 0)
    (hy : ∀ c ∈ times L w, c < y) (hg : Generic L w) :
    slope w y T < slope w y S := by
  have hS : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.mpr (mem_family.mp hs).2
  have hT : (0 : ℚ) < T.card := by exact_mod_cast Finset.card_pos.mpr (mem_family.mp ht).2
  rw [label_degree, Recurrence.delta] at hp hn
  have h₁ : (0 : ℚ) < (r : ℚ) * size true S - (s : ℚ) * size false S := by
    exact_mod_cast hp
  have h₂ : (r : ℚ) * size true T - (s : ℚ) * size false T < 0 := by
    exact_mod_cast hn
  have hr : rate T < rate S := by
    unfold rate
    rw [div_lt_div_iff₀ hT hS]
    by_contra! h
    have hu := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ (r : ℚ) + s by positivity)
    have hpos := mul_pos h₁ hT
    have hneg := mul_neg_of_neg_of_pos h₂ hS
    simp only [card_eq_sizes S, card_eq_sizes T, Nat.cast_add] at hu hpos hneg
    linarith only [hu, hpos, hneg]
  obtain ⟨c, hc, he⟩ := crossing_of_rate hs ht hd hr hg
  exact (slope_turn (show c - 1 < c by linarith) (hy c hc) he hr).2

end BLMMRPrimitive.Flags
