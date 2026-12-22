import KroneckerBinomialBudgetBound
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The elementary binomial entropy estimate used in Corollary 10.12 (`cor:upper-bound`, p. 211). -/
noncomputable section
set_option autoImplicit false

namespace KroneckerBinomialEntropy

/-- A single term of the binomial expansion bounds the logarithm. -/
theorem log_choose_le (N k : ℕ) (hk : k ≤ N) (x : ℝ) (hx : 0 < x) :
    Real.log (N.choose k : ℝ) ≤ (N : ℝ) * Real.log (1 + x) -
      (k : ℝ) * Real.log (x) := by
  have hc : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have h := Real.log_le_log (mul_pos hc (pow_pos hx k))
    (KroneckerBinomialTermBound.binomial_term_bound N k hk x hx.le)
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (pow_pos hx k)),
    Real.log_pow, Real.log_pow] at h
  linarith

/-- The optimizing parameter x = k/(N-k) gives binary entropy. -/
theorem optimized (N k : ℝ) (hk : 0 < k) (hkN : k < N) :
    N * Real.log (1 + k / (N - k)) - k * Real.log (k / (N - k)) =
      N * Real.binEntropy (k / N) := by
  have hN : 0 < N := hk.trans hkN
  have hd : 0 < N - k := sub_pos.mpr hkN
  have hsum : 1 + k / (N - k) = N / (N - k) := by
    field_simp
    ring
  have hsub : 1 - k / N = (N - k) / N := by
    field_simp
  rw [hsum, Real.binEntropy, hsub, Real.log_inv, Real.log_inv,
    Real.log_div (ne_of_gt hN) (ne_of_gt hd),
    Real.log_div (ne_of_gt hk) (ne_of_gt hd),
    Real.log_div (ne_of_gt hk) (ne_of_gt hN),
    Real.log_div (ne_of_gt hd) (ne_of_gt hN)]
  field_simp
  ring

theorem log_choose_le_entropy (N k : ℕ) (hk : 0 < k) (hkN : k < N) :
    Real.log (N.choose k : ℝ) ≤ (N : ℝ) * Real.binEntropy ((k : ℝ) / N) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkNR : (k : ℝ) < N := by exact_mod_cast hkN
  rw [← optimized (N : ℝ) (k : ℝ) hkR hkNR]
  exact log_choose_le N k hkN.le _ (div_pos hkR (sub_pos.mpr hkNR))

/-- NormBinomLogBd in Definition 10.11 (`def:upper-bound-functions`, p. 211). -/
theorem entropy_formula (x : ℝ) :
    Real.binEntropy x = -x * Real.log (x) - (1 - x) * Real.log (1 - x) := by
  simp only [Real.binEntropy, Real.log_inv]
  ring

end KroneckerBinomialEntropy
