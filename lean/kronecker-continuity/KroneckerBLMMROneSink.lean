import KroneckerBLMMRPrimitive
import KroneckerBLMMRWeightedBinomial

/-!
# The primitive coefficient with one sink

Use the frame (3, 3b−1). The first row of the rectangle is a binomial
sequence. On the second row the weighted convolution gives the difference
of the two entries. The support condition selects the negative side until
the final index, where it selects the positive side.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence

variable {m b s q : ℕ} {D : Table ℤ}

private theorem one_sink_axis
    (h : Solution 1 b 3 s (binLeft m s) (binRight m 3) D) (hq : q ≤ b) :
    (D 0 q).1 = ((3*m).choose q : ℤ) := by
  have hz : (∑ j ∈ Finset.range q, ((3*m).choose j : ℤ) * (D 0 (q-j)).2) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hd : 0 ≤ delta 3 s 0 (q-j) := by
      simp only [delta, Nat.cast_zero, mul_zero, sub_zero]
      positivity
    rw [h.minus 0 (q-j) (by decide) (by omega) (by omega) hd, mul_zero]
  have ht : (∑ j ∈ Finset.range (q+1), ((3*m).choose j : ℤ) * (D 0 (q-j)).2) =
      ((3*m).choose q : ℤ) := by
    rw [Finset.sum_range_succ, hz, zero_add, Nat.sub_self, h.origin]
    simp
  rw [Finset.sum_range_succ'] at ht
  have hr : rightTail (binRight m 3) D 0 q + (D 0 q).2 =
      ((3*m).choose q : ℤ) := by
    simpa only [rightTail, binRight, Nat.sub_zero, Nat.mul_comm m 3,
      Nat.choose_zero_right, Nat.cast_one, one_mul] using ht
  have he := h.balance 0 q (by decide) hq
  rw [add_comm (D 0 q).2, hr] at he
  simpa [leftTail] using he

/-- The signed entry is nonpositive at the endpoint and nonnegative before it. -/
private def rowTerm (m s q : ℕ) : ℤ :=
  (m : ℤ) * ((s : ℤ) - 3 * q) * (m.choose q : ℤ)

private theorem one_sink_step
    (h : Solution 1 b 3 s (binLeft m s) (binRight m 3) D) (hq : q ≤ b) (hs : q ≤ s)
    (ih : ∀ n < q, (D 1 n).2 = rowTerm m s n) :
    (D 1 q).2 = (D 1 q).1 + rowTerm m s q := by
  have hl : leftTail (binLeft m s) D 1 q =
      (m : ℤ) * ((s : ℤ) - q) * ((3*m).choose q : ℤ) := by
    simp [leftTail, binLeft, one_sink_axis h hq, Nat.cast_sub hs]
  have hr : rightTail (binRight m 3) D 1 q =
      ∑ j ∈ Finset.range q, ((2*m).choose (j+1) : ℤ) * rowTerm m s (q-(j+1)) := by
    unfold rightTail
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [ih (q-(j+1)) (by omega), binRight, show (3 : ℕ) - 1 = 2 by decide,
      Nat.mul_comm m 2]
  have hw : (∑ j ∈ Finset.range (q+1), ((2*m).choose j : ℤ) * rowTerm m s (q-j)) =
      (m : ℤ) * ((s : ℤ) - q) * ((3*m).choose q : ℤ) := by
    simpa only [rowTerm, show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num,
      show (2 : ℕ) + 1 = 3 by decide] using weighted_binomial m 2 s q
  rw [Finset.sum_range_succ', ← hr, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, ← hl] at hw
  have he := h.balance 1 q le_rfl hq
  rw [← hw] at he
  omega

theorem computed_one_sink (m b : ℕ) (hb : 0 < b) :
    computed m 1 b 3 (3*b-1) = (m : ℤ) * (m.choose b : ℤ) := by
  let s := 3*b-1
  let D := solve 1 b 3 s (binLeft m s) (binRight m 3)
  have hs : b ≤ s := by unfold s; omega
  have hd : delta 3 s 1 b = 1 := by norm_num [delta, s]; omega
  have h : Solution 1 b 3 s (binLeft m s) (binRight m 3) D :=
    solve_spec 1 b 3 s (binLeft m s) (binRight m 3)
      (fun _ _ hp _ hn => no_tie (a := 1) (r := 3) (by decide) (by decide) hd hp hn)
  have hrow : ∀ n < b, (D 1 n).2 = rowTerm m s n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hn' : delta 3 s 1 n ≤ 0 := by norm_num [delta, s]; omega
      have hp := h.plus 1 n le_rfl hn.le (by omega) hn'
      have he := one_sink_step h hn.le (hn.le.trans hs)
        (fun k hk => ih k hk (hk.trans hn))
      rw [hp, zero_add] at he
      exact he
  have he := one_sink_step h le_rfl hs hrow
  have hz := h.minus 1 b le_rfl le_rfl (by omega) (by omega)
  have ht : rowTerm m s b = -((m : ℤ) * (m.choose b : ℤ)) := by
    rw [rowTerm, show (s : ℤ) - 3 * b = -1 by unfold s; omega]
    ring
  rw [hz, ht] at he
  change (D 1 b).1 = _
  omega

theorem coefficient_one_sink {m b : ℕ} (hm : 3 ≤ m) (hb : 0 < b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m 1 b) = (m : ℚ) * (m.choose b : ℚ) := by
  have hd : delta 3 (3*b-1) 1 b = 1 := by norm_num [delta]; omega
  rw [coefficient_eq_computed (a := 1) (r := 3) (s := 3*b-1)
      hm (by decide) hb (by simp) (by decide) (by omega) hd,
    computed_one_sink m b hb]
  simp

end BLMMRPrimitive
