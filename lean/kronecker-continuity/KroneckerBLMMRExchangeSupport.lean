import KroneckerBLMMRPrimitive

/-!
# Primitive convolution for opposite determinant cuts

Every nonzero term of the first array lies weakly above the primitive
slope. Its complement lies weakly below that slope, where the second
array vanishes except at the origin.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence
open scoped BigOperators

theorem pair_single {m a b r s u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hr : a < r) (hs : b < s) (hu : a < u) (hv : b < v)
    (hd : delta r s a b = 1) (he : delta v u b a = 1) :
    (∑ q ∈ Finset.range (b + 1), ∑ p ∈ Finset.range (a + 1),
      directPlus m r s p q * directPlus m u v (a - p) (b - q)) = directPlus m r s a b := by
  have hz (p q : ℕ) (hp : p ≤ a) (hq : q ≤ b) (hne : p ≠ a ∨ q ≠ b) :
      directPlus m r s p q * directPlus m u v (a - p) (b - q) = 0 := by
    by_cases hneg : delta r s p q < 0
    · have hn : p + q ≠ 0 := by
        intro h
        simp [delta, show p = 0 by omega, show q = 0 by omega] at hneg
      have hzero := directPlus_zero (m := m) (ha.trans hr) (hb.trans hs)
        (hq.trans hs.le) hn hneg.le
      rw [hzero, zero_mul]
    have hsl := slope_nonneg hr hd hp (le_of_not_gt hneg)
    have hc : 0 ≤ (b : ℤ) * ((a - p : ℕ) : ℤ) - (a : ℤ) * ((b - q : ℕ) : ℤ) := by
      rw [Nat.cast_sub hp, Nat.cast_sub hq]
      linarith only [hsl]
    have hmul := mul_nonneg (Int.natCast_nonneg v) hc
    have hid := delta_identity he (b - q) (a - p)
    have hcut : 0 ≤ delta v u (b - q) (a - p) := by
      by_contra h
      have hlt := mul_neg_of_pos_of_neg (show 0 < (b : ℤ) by omega) (lt_of_not_ge h)
      rw [hid] at hlt
      exact (not_lt_of_ge (add_nonneg hmul (Int.natCast_nonneg (b - q)))) hlt
    have hle : (u : ℤ) * ((b - q : ℕ) : ℤ) - (v : ℤ) * ((a - p : ℕ) : ℤ) ≤ 0 :=
      sub_nonpos.mpr (sub_nonneg.mp hcut)
    have hn : (a - p) + (b - q) ≠ 0 := by omega
    have hzero := directPlus_zero (m := m) (ha.trans hu) (hb.trans hv)
      ((Nat.sub_le b q).trans hv.le) hn hle
    rw [hzero, mul_zero]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr (Nat.lt_succ_self b))]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_self a))]
    · simp [directPlus_origin]
    · intro p hp hne
      exact hz p b (Nat.le_of_lt_succ (Finset.mem_range.mp hp)) le_rfl (Or.inl hne)
  · intro q hq hne
    apply Finset.sum_eq_zero
    intro p hp
    exact hz p q (Nat.le_of_lt_succ (Finset.mem_range.mp hp))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) (Or.inr hne)

end BLMMRPrimitive
