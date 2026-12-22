import KroneckerBLMMRFlagExtreme

/-!
# The first jump of a pure flag

All nonempty subsets on one arm have the same rate. Strictly decreasing
weights place the first jump above the average of the other jumps for
every parameter.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

theorem pure_rate {R : Finset Label} {t : Bool} (hR : R.Nonempty)
    (ht : ∀ i ∈ R, i.1 = t) : rate R = if t then 1 else 0 := by
  cases t with
  | false =>
    have hp : part true R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hj
      exact Bool.false_ne_true ((ht j hmem).symm.trans he)
    simp [rate, size, hp]
  | true =>
    have hp : part true R = R := by
      ext j
      rw [part, Finset.mem_filter]
      exact ⟨And.left, fun h => ⟨h, ht j h⟩⟩
    have hn : (R.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR).ne'
    change rate R = 1
    rw [rate, size, hp, div_self hn]

/-- The first label gives a strict slope comparison for every pure
support of size at least two, including nonconsecutive supports. -/
theorem pure_first {L R : Finset Label} {w : Label → ℚ} {t : Bool}
    (x : ℚ) (hw : Decreasing L w) (hR : R ⊆ L) (hc : 1 < R.card)
    (ht : ∀ i ∈ R, i.1 = t) :
    ∃ i ∈ R, (∀ j ∈ R, i.2 ≤ j.2) ∧ slope w x (R.erase i) < slope w x {i} := by
  have hn : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image R (fun j => j.2) hn
  refine ⟨i, hi, hmin, ?_⟩
  have hpos : 0 < (R.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  have hrest : (R.erase i).Nonempty := Finset.card_pos.mp hpos
  have hw' (j : Label) (hj : j ∈ R.erase i) : w j < w i := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have he : i.1 = j.1 := (ht i hi).trans (ht j hmem).symm
    apply hw i (hR hi) j (hR hmem) he
    exact lt_of_le_of_ne (hmin j hmem) (fun h => hne (Prod.ext he.symm h.symm))
  have hsum : (∑ j ∈ R.erase i, w j) < ∑ _j ∈ R.erase i, w i := by
    apply Finset.sum_lt_sum (fun j hj => (hw' j hj).le)
    obtain ⟨j, hj⟩ := hrest
    exact ⟨j, hj, hw' j hj⟩
  have hm : mean w (R.erase i) < mean w {i} := by
    unfold mean
    rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
    apply (div_lt_iff₀ (show (0 : ℚ) < (R.erase i).card by exact_mod_cast hpos)).mpr
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
    exact hsum
  have hr := pure_rate hrest (fun j hj => ht j (Finset.mem_erase.mp hj).2)
  have hs := pure_rate (Finset.singleton_nonempty i)
    (fun j hj => ht j (Finset.singleton_subset_iff.mpr hi hj))
  unfold slope
  rw [hr, hs]
  linarith only [hm]

end BLMMRPrimitive.Flags
