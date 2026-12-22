import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic

set_option autoImplicit false

/-! Lemma 5.4. The finite-sum estimate in the real-variable radius proof.
The analytic change-of-origin formula is an explicit hypothesis here; the
theorems do not assert the complete algebraic-radius lemma. -/
noncomputable section
namespace KroneckerAlgebraic

theorem coefficient_bound_of_binomial_majorant (a b : ℕ → ℝ) (x y : ℝ)
    (hy : 0 ≤ y) (hb : ∀ k, 0 ≤ b k)
    (hconv : Summable (fun k => b k * y ^ k))
    (hterm : ∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) * a n * x ^ (n - k) ≤ b k)
    (n : ℕ) : a n * (x + y) ^ n ≤ ∑' k, b k * y ^ k := by
  have he : a n * (x + y) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * a n * x ^ (n - k)) * y ^ k := by
    rw [add_comm x y, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), b k * y ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hterm n k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        (pow_nonneg hy k)
    _ ≤ ∑' k, b k * y ^ k :=
      Summable.sum_le_tsum _ (fun k _ => mul_nonneg (hb k) (pow_nonneg hy k)) hconv

theorem radius_ge_of_binomial_majorant (a b : ℕ → ℝ) (x y : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hy : 0 ≤ y) (hxy : 0 ≤ x + y) (hb : ∀ k, 0 ≤ b k)
    (hconv : Summable (fun k => b k * y ^ k))
    (hterm : ∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) * a n * x ^ (n - k) ≤ b k) :
    ENNReal.ofReal (x + y) ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound
    (FormalMultilinearSeries.ofScalars ℝ a) (∑' k, b k * y ^ k)
    (r := Real.toNNReal (x + y))
  intro n
  simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
    abs_of_nonneg (ha n), Real.coe_toNNReal (x + y) hxy] using
    coefficient_bound_of_binomial_majorant a b x y hy hb hconv hterm n

end KroneckerAlgebraic
