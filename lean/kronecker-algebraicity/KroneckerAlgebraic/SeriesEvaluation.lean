import KroneckerAlgebraic.PositiveRadius
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! Real evaluation of convergent rational series and their polynomial relations for §5. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open Polynomial Finset

/-- Evaluation of a rational formal series at a real argument by a convergent sum. -/
def SeriesEvaluates (H : PowerSeries ℚ) (x y : ℝ) : Prop :=
  HasSum (fun n => ((PowerSeries.coeff n H : ℚ) : ℝ) * x ^ n) y

theorem SeriesEvaluates.add {H J : PowerSeries ℚ} {x y z : ℝ}
    (hH : SeriesEvaluates H x y) (hJ : SeriesEvaluates J x z) :
    SeriesEvaluates (H + J) x (y + z) := by
  simpa only [SeriesEvaluates, map_add, Rat.cast_add, add_mul] using HasSum.add hH hJ

theorem SeriesEvaluates.mul {H J : PowerSeries ℚ} {x y z : ℝ}
    (hH : SeriesEvaluates H x y) (hJ : SeriesEvaluates J x z) :
    SeriesEvaluates (H * J) x (y * z) := by
  have hs := hasSum_sum_range_mul_of_summable_norm hH.summable.norm hJ.summable.norm
  rw [hH.tsum_eq, hJ.tsum_eq] at hs
  unfold SeriesEvaluates
  convert hs using 2 with n
  rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => ((PowerSeries.coeff k H * PowerSeries.coeff l J : ℚ) : ℝ) * x ^ n)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Rat.cast_mul]
  have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  calc
    _ = ((PowerSeries.coeff k H : ℚ) : ℝ) * ((PowerSeries.coeff (n - k) J : ℚ) : ℝ) *
        x ^ (k + (n - k)) := by rw [hn]
    _ = _ := by rw [pow_add]; ring

theorem seriesEvaluates_polynomial (p : Polynomial ℚ) (x : ℝ) :
    SeriesEvaluates p x (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.coe_add, map_add] using hp.add hq
  | monomial n a =>
    unfold SeriesEvaluates
    simp only [Polynomial.aeval_monomial]
    convert hasSum_ite_eq n ((a : ℝ) * x ^ n) using 2 with k
    · by_cases h : k = n <;> simp [Polynomial.coe_monomial, PowerSeries.coeff_monomial, h]
    · rfl

theorem SeriesEvaluates.pow {H : PowerSeries ℚ} {x y : ℝ}
    (hH : SeriesEvaluates H x y) (n : ℕ) : SeriesEvaluates (H ^ n) x (y ^ n) := by
  induction n with
  | zero => simpa using seriesEvaluates_polynomial (1 : Polynomial ℚ) x
  | succ n ih => simpa only [pow_succ] using ih.mul hH

/-- A convergent series carries every formal polynomial relation to a real relation. -/
theorem SeriesEvaluates.aeval {H : PowerSeries ℚ} {x y : ℝ}
    (hH : SeriesEvaluates H x y) (A : Polynomial (Polynomial ℚ)) :
    SeriesEvaluates (aeval H A) x ((A.map (aeval x).toRingHom).eval y) := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB => simpa only [map_add, Polynomial.map_add, eval_add] using hA.add hB
  | monomial n p =>
    have hp := (seriesEvaluates_polynomial p x).mul (hH.pow n)
    simpa only [aeval_monomial, map_monomial, eval_monomial,
      PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hp

theorem SeriesEvaluates.annihilator {H : PowerSeries ℚ} {x y : ℝ}
    (hH : SeriesEvaluates H x y) (A : Polynomial (Polynomial ℚ))
    (hA : Polynomial.aeval H A = 0) : (A.map (Polynomial.aeval x).toRingHom).eval y = 0 := by
  have h := hH.aeval A
  rw [hA] at h
  have hz : SeriesEvaluates 0 x 0 := by simpa using seriesEvaluates_polynomial 0 x
  exact h.unique hz

end KroneckerAlgebraic
