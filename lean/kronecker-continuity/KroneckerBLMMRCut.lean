import KroneckerBLMMRRecurrence

/-! The determinant cut equals the slope cut with the primitive endpoint included. -/
set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence

variable {a b r s p q : ℕ}

theorem delta_identity (hd : delta r s a b = 1) (p q : ℕ) :
    (a : ℤ) * delta r s p q =
      r * ((a : ℤ) * q - (b : ℤ) * p) + p := by
  unfold delta at *
  linear_combination (p : ℤ) * hd

/-- For nonnegative determinant, a negative slope difference would cost
at least r, but the correction term p is strictly smaller. -/
theorem slope_nonneg (hr : a < r) (hd : delta r s a b = 1)
    (hp : p ≤ a) (h : 0 ≤ delta r s p q) :
    0 ≤ (a : ℤ) * q - (b : ℤ) * p := by
  have hi := delta_identity hd p q
  have hn := mul_nonneg (Int.natCast_nonneg a) h
  by_contra hneg
  have hs : (a : ℤ) * q - (b : ℤ) * p ≤ -1 := by omega
  have hu := mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg r)
  have hpr : (p : ℤ) < r := by omega
  linarith

theorem no_tie (ha : 0 < a) (hr : a < r) (hd : delta r s a b = 1)
    (hp : p ≤ a) (hn : p + q ≠ 0) : delta r s p q ≠ 0 := by
  intro hz
  have hs := slope_nonneg hr hd hp (le_of_eq hz.symm)
  have hmul := mul_nonneg (Int.natCast_nonneg r) hs
  have hi := delta_identity hd p q
  rw [hz, mul_zero] at hi
  have hp0 : p = 0 := by omega
  subst p
  have hq : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hpos : 0 < (r : ℤ) * q := by positivity
  simp only [delta, Nat.cast_zero, mul_zero, sub_zero] at hz
  exact hpos.ne' hz

/-- The exceptional point d itself belongs to the positive side. -/
theorem positive_cut (ha : 0 < a) (hr : a < r) (hd : delta r s a b = 1)
    (hp : p ≤ a) :
    0 < delta r s p q ↔ (p = a ∧ q = b) ∨ (b : ℤ) * p < (a : ℤ) * q := by
  have hi := delta_identity hd p q
  constructor
  · intro h
    have hs := slope_nonneg hr hd hp h.le
    by_cases ht : (b : ℤ) * p < (a : ℤ) * q
    · exact Or.inr ht
    have he : (a : ℤ) * q - (b : ℤ) * p = 0 := by omega
    rw [he, mul_zero, zero_add] at hi
    have hlo := mul_le_mul_of_nonneg_left (show 1 ≤ delta r s p q by omega)
      (Int.natCast_nonneg a)
    rw [mul_one] at hlo
    have hpa : p = a := by omega
    subst p
    left
    refine ⟨rfl, ?_⟩
    have h' : (a : ℤ) * q = (a : ℤ) * b := by linarith
    have hq := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega) h'
    exact_mod_cast hq
  · rintro (⟨rfl, rfl⟩ | hs)
    · rw [hd]
      decide
    · have hmul := mul_pos (show (0 : ℤ) < r by omega) (sub_pos.mpr hs)
      by_contra hn
      have hn' := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) (not_lt.mp hn)
      linarith [Int.natCast_nonneg p]

end BLMMRPrimitive
