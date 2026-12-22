import Mathlib

/-!
# Binomial convolution for reflection

Multiplication by a power of 1 + X gives a triangular transform of an
integer sequence. Its diagonal entries are one, so equality of the
transforms through degree a implies equality through the same degree.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Mutation
open Polynomial
open scoped BigOperators

def «conv» (n : ℕ) (f : ℕ → ℤ) (p : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (p + 1), (n.choose j : ℤ) * f (p - j)

theorem conv_poly (n : ℕ) (F : Polynomial ℤ) (p : ℕ) :
    «conv» n F.coeff p = ((1 + X)^n * F).coeff p := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [«conv», Polynomial.coeff_one_add_X_pow]

private theorem binomial_coeff (n p : ℕ) :
    PowerSeries.coeff p ((1 + (PowerSeries.X : PowerSeries ℤ)) ^ n) = (n.choose p : ℤ) := by
  have he : (1 + (PowerSeries.X : PowerSeries ℤ)) ^ n =
      (((1 + (X : Polynomial ℤ)) ^ n : Polynomial ℤ) : PowerSeries ℤ) := by simp
  rw [he, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private theorem conv_series (n : ℕ) (f : ℕ → ℤ) :
    PowerSeries.mk («conv» n f) =
      (1 + (PowerSeries.X : PowerSeries ℤ)) ^ n * PowerSeries.mk f := by
  apply PowerSeries.ext
  intro p
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [«conv», binomial_coeff, PowerSeries.coeff_mk]

theorem conv_add (n m : ℕ) (f : ℕ → ℤ) (p : ℕ) :
    «conv» (n + m) f p = «conv» n («conv» m f) p := by
  have he : PowerSeries.mk («conv» (n + m) f) = PowerSeries.mk («conv» n («conv» m f)) := by
    rw [conv_series, conv_series, conv_series, pow_add, mul_assoc]
  simpa only [PowerSeries.coeff_mk] using
    congrArg (fun F : PowerSeries ℤ => PowerSeries.coeff p F) he

theorem conv_head (n : ℕ) (f : ℕ → ℤ) (p : ℕ) :
    «conv» n f p = f p + ∑ j ∈ Finset.range p,
      (n.choose (j + 1) : ℤ) * f (p - (j + 1)) := by
  rw [«conv», Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  exact add_comm _ _

theorem conv_cancel {a n : ℕ} {f g : ℕ → ℤ}
    (h : ∀ p ≤ a, «conv» n f p = «conv» n g p) : ∀ p ≤ a, f p = g p := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    have ht : (∑ j ∈ Finset.range p, (n.choose (j + 1) : ℤ) * f (p - (j + 1))) =
        ∑ j ∈ Finset.range p, (n.choose (j + 1) : ℤ) * g (p - (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [ih (p - (j + 1)) (by omega) (by omega)]
    have he := h p hp
    rw [conv_head, conv_head, ht] at he
    exact add_right_cancel he

theorem conv_flip (n : ℕ) (f : ℕ → ℤ) (p : ℕ) :
    «conv» n f p = ∑ i ∈ Finset.range (p + 1), (n.choose (p - i) : ℤ) * f i := by
  rw [«conv», ← Finset.sum_range_reflect (fun j => (n.choose j : ℤ) * f (p - j)) (p + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Nat.add_sub_cancel, show p - (p - i) = i by omega]

end BLMMRPrimitive.Mutation
