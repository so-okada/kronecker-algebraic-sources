import KroneckerAlgebraic.Nonsquare
import KroneckerManuscriptCorollaries
import KroneckerCentralValueThree

set_option autoImplicit false

/-! Sections 6–7. Here `profile` is the continuity project’s coprime slope function F_m.
Continuity Corollary 10.14 (p. 214) uses the second identity of Weist, Theorem 6.6.
Lean derives the adjacent limit from the finite formula and identifies it with
the value of the profile at slope one in `profile_central_value`.
The proof of Theorem 1.1 in Section 6.2 uses the value at slope one in (6.17).
The separation statement takes algebraicity at 3/2 as a hypothesis. -/
noncomputable section
namespace KroneckerAlgebraic
open KroneckerManuscriptCorollaries KroneckerAdjacentFormulaValue
open KroneckerAdjacentParameters
/-- Equation (6.17), p. 108. The equality follows by exponentiating
`KroneckerManuscriptCorollaries.profile_central_value` for fixed m ≥ 3.
Here `binomialSlope m` is (m − 1)². -/
theorem exp_profile_one (m : ℕ) (hm : 3 ≤ m) :
    Real.exp (profile m hm 1) =
      ((binomialSlope m : ℝ) ^ binomialSlope m) /
        (((m * (m - 2) : ℕ) : ℝ) ^ (m * (m - 2))) := by
  rw [profile_central_value]
  have hA : 0 < (binomialSlope m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (adjacent_parameter_bounds m hm).1)
  have hB : 0 < ((m * (m - 2) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m - 2))
  simp only [centralValue, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hA, Real.exp_log hB]
/-- Theorem 1.1 at slope one, using the quotient of natural powers in (6.17). -/
theorem exp_profile_one_algebraic (m : ℕ) (hm : 3 ≤ m) :
    IsAlgebraic ℚ (Real.exp (profile m hm 1)) := by
  rw [exp_profile_one]
  rw [div_eq_mul_inv]
  exact ((isAlgebraic_natCast (R := ℚ) (binomialSlope m)).pow _).mul
    ((isAlgebraic_natCast (R := ℚ) (m * (m - 2))).pow _).inv
/-- The central exponential for the three-arrow quiver. -/
theorem exp_profile_three_one : Real.exp (profile 3 (by omega) 1) = 256 / 27 := by
  rw [profile_central_value, KroneckerCentralValueThree.central_value_three]
  exact Real.exp_log (by norm_num)
/-- Separation for Corollary 1.2 at 1 and 3/2 under the two displayed hypotheses. -/
theorem profile_separation (m : ℕ) (hm : 3 ≤ m) (gs : GelfondSchneider)
    (ha : IsAlgebraic ℚ (Real.exp (profile m hm (3 / 2)))) :
    normalized m (profile m hm) 1 ≠ normalized m (profile m hm) (3 / 2) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have h1 : (1 : ℝ) ∈ KroneckerManuscriptTarget.interior m :=
    ⟨KroneckerEndpointRoots.lowerRoot_lt_one hmR,
      KroneckerEndpointRoots.one_lt_upperRoot hmR⟩
  exact uniform_separation m hm (profile m hm) gs (profile_positive m hm 1 h1)
    (exp_profile_one_algebraic m hm) ha

end KroneckerAlgebraic
