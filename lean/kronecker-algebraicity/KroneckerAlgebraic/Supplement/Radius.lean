import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Definition 5.1 and Lemma 5.2 of `kronecker-algebraic.tex` for arbitrary real
coefficients. Taking the supremum in the extended nonnegative reals also
covers radius zero and unbounded sets of admissible radii. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Supplement
open scoped ENNReal

/-- Definition 5.1. Only finite nonnegative real radii enter the supremum. -/
def radius (H : PowerSeries ℝ) : ℝ≥0∞ :=
  sSup {r | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧
    Summable (fun n : ℕ => |PowerSeries.coeff n H| * t ^ n)}

/-- Lemma 5.2. Absolute convergence at any real point inside the radius. -/
theorem radius_absolute (H : PowerSeries ℝ) (x : ℝ)
    (hx : ENNReal.ofReal |x| < radius H) :
    Summable (fun n : ℕ => |PowerSeries.coeff n H| * |x| ^ n) := by
  by_contra h
  apply hx.not_ge
  apply sSup_le
  rintro r ⟨t, _, rfl, ht⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  apply h
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hlt.le n)
      (abs_nonneg _)) ht

end KroneckerAlgebraic.Supplement
