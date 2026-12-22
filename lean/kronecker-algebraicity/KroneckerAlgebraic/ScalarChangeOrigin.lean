import KroneckerAlgebraic.CoefficientRadius
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false

/-! Lemma 5.4. Scalar Taylor coefficients after translating the center. These identities
derive the binomial majorant from mathlib's analytic change of origin. -/
noncomputable section
namespace KroneckerAlgebraic
open FormalMultilinearSeries
open scoped NNReal ENNReal Topology

theorem scalar_changeOriginSeries_apply (a : ℕ → ℝ) (x : ℝ) (k l : ℕ) :
    (ofScalars ℝ a).changeOriginSeries k l (fun _ => x) (fun _ => 1) =
      ((k + l).choose k : ℝ) * a (k + l) * x ^ l := by
  classical
  have hterm (s : {s : Finset (Fin (k + l)) // s.card = l}) :
      (ofScalars ℝ a).changeOriginSeriesTerm k l s s.2
        (fun _ => x) (fun _ => 1) = a (k + l) * x ^ l := by
    rw [changeOriginSeriesTerm_apply]
    simp [ofScalars, List.prod_ofFn, Finset.prod_piecewise, s.2]
  simp only [changeOriginSeries, sum_apply, hterm,
    Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Nat.choose_symm_add]
  ring

theorem hasSum_scalar_changeOrigin (a : ℕ → ℝ) (x : ℝ)
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius) (k : ℕ) :
    HasSum (fun l => ((k + l).choose k : ℝ) * a (k + l) * x ^ l)
      (((ofScalars ℝ a).changeOrigin x).coeff k) := by
  have h := ((ofScalars ℝ a).hasFPowerSeriesOnBall_changeOrigin k
    (lt_of_le_of_lt (by simp) hx)).hasSum (mem_eball_zero_iff.mpr hx)
  convert! hasSum_apply h (fun _ => 1) using 1 <;>
    simp only [zero_add, scalar_changeOriginSeries_apply, FormalMultilinearSeries.coeff,
      Pi.one_def]

theorem scalar_changeOrigin_nonneg (a : ℕ → ℝ) (x : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hx : 0 ≤ x)
    (hr : (‖x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius) (k : ℕ) :
    0 ≤ ((ofScalars ℝ a).changeOrigin x).coeff k := by
  rw [← (hasSum_scalar_changeOrigin a x hr k).tsum_eq]
  exact tsum_nonneg fun l => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _))
    (pow_nonneg hx _)

theorem scalar_changeOrigin_majorant (a : ℕ → ℝ) (x : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hx : 0 ≤ x)
    (hr : (‖x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius)
    (n k : ℕ) (hkn : k ≤ n) :
    (n.choose k : ℝ) * a n * x ^ (n - k) ≤
      ((ofScalars ℝ a).changeOrigin x).coeff k := by
  have hs := hasSum_scalar_changeOrigin a x hr k
  rw [← hs.tsum_eq]
  convert hs.summable.le_tsum (n - k) (fun l _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _)) (pow_nonneg hx _)) using 1
  · simp [Nat.add_sub_of_le hkn]

/-- A convergent Taylor series at a positive center supplies a coefficient
bound for the original series beyond that center. -/
theorem radius_ge_of_changeOrigin (a : ℕ → ℝ) (x y : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : (‖x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius)
    (hyr : (‖y‖₊ : ℝ≥0∞) < ((ofScalars ℝ a).changeOrigin x).radius) :
    ENNReal.ofReal (x + y) ≤ (ofScalars ℝ a).radius := by
  apply radius_ge_of_binomial_majorant a ((ofScalars ℝ a).changeOrigin x).coeff x y
    ha hy (add_nonneg hx hy) (scalar_changeOrigin_nonneg a x ha hx hr)
  · simpa only [apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using
      ((ofScalars ℝ a).changeOrigin x).summable (mem_eball_zero_iff.mpr hyr)
  · exact scalar_changeOrigin_majorant a x ha hx hr

end KroneckerAlgebraic
