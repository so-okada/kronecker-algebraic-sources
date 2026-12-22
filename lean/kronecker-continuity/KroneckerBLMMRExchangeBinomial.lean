import Mathlib

/-!
# Two binomial convolutions modulo N

At each degree j between 1 and a, the factor j divides a!. Consequently
the coefficient of degree j in the product of the two binomial series
is divisible by N when N times a! divides the sum of the exponents.
All calculations use natural coefficients, including the case N = 0.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open scoped BigOperators

private theorem choose_multiple {M N a k : ℕ} (hd : N * a.factorial ∣ M)
    (hk : k+1 ≤ a) : N ∣ M.choose (k+1) := by
  cases M with
  | zero => simp
  | succ M =>
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.succ_pos k) hk
    obtain ⟨d, hd⟩ := hd
    refine ⟨c * d * M.choose k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    rw [← Nat.add_one_mul_choose_eq, hd, hc]
    ring

private theorem convolution_coeff (a : ℕ) (F G : PowerSeries ℕ) :
    PowerSeries.coeff a (F * G) =
      ∑ p ∈ Finset.range (a+1), PowerSeries.coeff p F * PowerSeries.coeff (a-p) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem choose_product (x y : ℕ) :
    PowerSeries.mk (Nat.choose x) * PowerSeries.mk (Nat.choose y) =
      PowerSeries.mk (Nat.choose (x+y)) := by
  apply PowerSeries.ext
  intro n
  simp only [convolution_coeff, PowerSeries.coeff_mk]
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem choose_product_mod {M a N : ℕ} (hd : N * a.factorial ∣ M)
    (F : PowerSeries ℕ) :
    Nat.ModEq N (PowerSeries.coeff a (PowerSeries.mk (Nat.choose M) * F))
      (PowerSeries.coeff a F) := by
  rw [convolution_coeff, Finset.sum_range_succ']
  simp only [PowerSeries.coeff_mk, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  have hd' : N ∣ ∑ i ∈ Finset.range a, M.choose (i+1) * PowerSeries.coeff (a-(i+1)) F := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (choose_multiple hd (Finset.mem_range.mp hi)) _
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd').add_right (PowerSeries.coeff a F)

theorem convolution_mod {a x y N : ℕ} (hd : N * a.factorial ∣ x+y) (f g : ℕ → ℕ) :
    Nat.ModEq N
      (∑ p ∈ Finset.range (a+1),
        (∑ i ∈ Finset.range (p+1), x.choose i * f (p-i)) *
        (∑ j ∈ Finset.range (a-p+1), y.choose j * g (a-p-j)))
      (∑ p ∈ Finset.range (a+1), f p * g (a-p)) := by
  have h := choose_product_mod hd (PowerSeries.mk f * PowerSeries.mk g)
  rw [← choose_product x y, mul_mul_mul_comm] at h
  simpa only [convolution_coeff, PowerSeries.coeff_mk] using h

end BLMMRPrimitive
