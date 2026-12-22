import KroneckerAlgebraic.RationalTransport
/-! Theorem 1.1, Corollary 1.2 and supplementary results on endpoint behavior. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open Filter KroneckerManuscriptCorollaries KroneckerManuscriptTarget KroneckerEndpointRoots
open scoped Topology

/-- Theorem 1.1. Rational-slope algebraicity on the closed interval, including both endpoints. -/
theorem exp_profile_algebraic_rational_closed (m : ℕ) (hm : 3 ≤ m) (r : ℚ)
    (hr : (r : ℝ) ∈ interval m) :
    IsAlgebraic ℚ (Real.exp (profile m hm r)) := by
  by_cases hlo : lowerRoot m = (r : ℝ)
  · rw [← hlo]
    have h : profile m hm (lowerRoot m) = 0 :=
      KroneckerScopedDeleteMainAssembly.lower KroneckerReadableMain.geometry
        KroneckerReadableMain.localization KroneckerReadableMain.adjacent
        KroneckerReadableMain.counting m hm
    rw [h, Real.exp_zero]
    exact isAlgebraic_one
  · by_cases hhi : (r : ℝ) = upperRoot m
    · rw [hhi]
      have h : profile m hm (upperRoot m) = 0 :=
        KroneckerScopedDeleteMainAssembly.upper KroneckerReadableMain.geometry
          KroneckerReadableMain.localization KroneckerReadableMain.adjacent
          KroneckerReadableMain.counting m hm
      rw [h, Real.exp_zero]
      exact isAlgebraic_one
    · exact exp_profile_algebraic_rational m hm r
        ⟨lt_of_le_of_ne hr.1 hlo, lt_of_le_of_ne hr.2 hhi⟩

/-- The Lean proof of Corollary 1.2 uses 1 and 3/2 for every m ≥ 3.
For m ≥ 4 the manuscript separates 1 from a member of {2, 3}. -/
theorem exp_profile_three_half_algebraic (m : ℕ) (hm : 3 ≤ m) :
    IsAlgebraic ℚ (Real.exp (profile m hm (3 / 2))) := by
  have hhi : (3 : ℝ) / 2 < (KroneckerCurrentMechanicalNotation.Mrun m : ℝ) := by
    have h : (2 : ℝ) ≤ KroneckerCurrentMechanicalNotation.Mrun m := by
      have hn : 2 ≤ KroneckerCurrentMechanicalNotation.Mrun m := by
        unfold KroneckerCurrentMechanicalNotation.Mrun
        split <;> omega
      exact_mod_cast hn
    linarith
  exact exp_profile_algebraic_noninteger m 3 2 hm (by omega) (by decide) (by norm_num) hhi

/-- NormSlopeFct_m has no limit at either endpoint. -/
theorem no_endpoint_limits_proved (m : ℕ) (hm : 3 ≤ m) :
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (lowerRoot m)) (𝓝 l)) ∧
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (upperRoot m)) (𝓝 l)) :=
  no_endpoint_limits m hm PublishedInputs.gelfond_schneider (exp_profile_three_half_algebraic m hm)

/-- Both endpoint limit sets equal the same nondegenerate compact interval. -/
theorem endpoint_description_proved (m : ℕ) (hm : 3 ≤ m) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      normalized m (profile m hm) '' Set.Icc 1 ((m : ℝ) / 2) = Set.Icc a b ∧
      endpointCluster (normalized m (profile m hm)) (interior m) (lowerRoot m) = Set.Icc a b ∧
      endpointCluster (normalized m (profile m hm)) (interior m) (upperRoot m) = Set.Icc a b ∧
      (∀ r ∈ interior m, a * Real.sqrt (discriminant m r) ≤ profile m hm r ∧
        profile m hm r ≤ b * Real.sqrt (discriminant m r)) :=
  endpoint_description m hm PublishedInputs.gelfond_schneider (exp_profile_three_half_algebraic m hm)

end KroneckerAlgebraic
