import KroneckerAlgebraic.LogGrowthRadius
import KroneckerManuscriptLimitStatements
import KroneckerManuscriptCorollaries
import KroneckerManuscriptPeriodic
import KroneckerMechanicalWordSums

set_option autoImplicit false

/-! The radius formula of Lemma 6.21 for reduced noninteger slopes below the run bound.
The period has p + q edges. The growth rate in the period variable is q F_m(p/q).
See `IntegerProfile` for the integer case of the algebraicity argument. -/
noncomputable section
namespace KroneckerAlgebraic
open Filter KroneckerPeriodicWords KroneckerPeriodicTail
open KroneckerRationalWordRotation KroneckerRationalPeriodAlphabet
open KroneckerManuscriptCorollaries KroneckerManuscriptTarget KroneckerEndpointRoots
open scoped Topology

/-- A reduced noninteger slope in the fundamental interval satisfies the
strict upper bound `RunSlopeBound(m)` in continuity Theorem 5.12.
The upstream Lean name for this bound is `KroneckerCurrentMechanicalNotation.Mrun`.
For m = 4, equality would give p = 2q and contradict coprimality. -/
theorem noninteger_fundamental_lt_Mrun (m p q : ℕ) (hm : 3 ≤ m)
    (hq : 1 < q) (hc : p.Coprime q)
    (hhi : (p : ℝ) / q ≤ (m : ℝ) / 2) :
    (p : ℝ) / q < (KroneckerCurrentMechanicalNotation.Mrun m : ℝ) := by
  by_cases hm3 : m = 3
  · subst m
    norm_num [KroneckerCurrentMechanicalNotation.Mrun] at hhi ⊢
    linarith
  · by_cases hm4 : m = 4
    · subst m
      have hpne : p ≠ 2 * q := by
        intro hp
        have hd : q ∣ p := by rw [hp]; exact dvd_mul_left q 2
        have hg : Nat.gcd p q = q := Nat.gcd_eq_right hd
        have hq1 : q = 1 := hg.symm.trans hc.gcd_eq_one
        omega
      have hne : (p : ℝ) / q ≠ 2 := by
        intro he
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        have hpR : (p : ℝ) = 2 * (q : ℝ) := (div_eq_iff hq0).mp he
        exact hpne (by exact_mod_cast hpR)
      norm_num [KroneckerCurrentMechanicalNotation.Mrun] at hhi ⊢
      exact lt_of_le_of_ne hhi hne
    · have hmR : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
      rw [KroneckerCurrentMechanicalNotation.Mrun, ite_eq_right hm3,
        Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_ofNat]
      linarith

/-- Lemma 6.4, Claim 2. The rational period has p vertical edges. -/
theorem rationalPeriod_sum (p q : ℕ) (hq : 0 < q) : (rationalPeriod p q).sum = p := by
  have h := KroneckerMechanicalWordSums.mechanicalWord_sum_cast
    ((p : ℝ) / q) 0 0 q (by positivity)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmul : (q : ℝ) * ((p : ℝ) / q) = p := by field_simp
  simp only [KroneckerMechanicalRuns.mechanicalPrefix, Nat.cast_zero,
    zero_mul, zero_add, hmul, Int.floor_natCast, Int.floor_zero, sub_zero] at h
  unfold rationalPeriod
  exact_mod_cast h

theorem runWord_length (W : List ℕ) :
    (KroneckerWordCounts.runWord W).length = W.length + W.sum := by
  induction W with
  | nil => rfl
  | cons r W ih =>
    simp only [KroneckerWordCounts.runWord, List.flatMap_cons, List.length_append,
      KroneckerStack.runShape, List.length_cons, List.length_replicate,
      List.sum_cons] at ih ⊢
    omega

/-- Lemma 6.4, Claim 3. The rational run has p + q edges. -/
theorem rationalPeriod_edge_length (p q : ℕ) (hq : 0 < q) :
    (KroneckerWordCounts.runWord (rationalPeriod p q)).length = p + q := by
  rw [runWord_length, rationalPeriod_length, rationalPeriod_sum p q hq, Nat.add_comm]

/-- Internal series in the period variable, with zero constant coefficient.
The manuscript uses CtdColSeries in the edge variable; `rationalEdgeSeries`
expands this auxiliary series to exponents divisible by p+q. -/
def periodicCountSeries (m : ℕ) (W : List ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (periodicCount m W n : ℚ)

@[simp] theorem periodicCountSeries_coeff (m : ℕ) (W : List ℕ) (n : ℕ) :
    PowerSeries.coeff n (periodicCountSeries m W) =
      if n = 0 then 0 else (periodicCount m W n : ℚ) := by
  simp [periodicCountSeries]

theorem periodicCountSeries_nonneg (m : ℕ) (W : List ℕ) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (periodicCountSeries m W) := by
  rw [periodicCountSeries_coeff]
  split_ifs <;> positivity

/-- Radius in the period variable, before the edge expansion in Lemma 6.21. -/
theorem periodicCountSeries_radius (m : ℕ) (hm : 3 ≤ m) (W : List ℕ)
    (hne : W ≠ []) (hW : ∀ r ∈ W, 1 ≤ r ∧ r ≤ m - 1) :
    PositiveRadius (periodicCountSeries m W) (Real.exp (-periodicGrowth m W)) := by
  apply positiveRadius_of_log_growth _ _ (periodicCountSeries_nonneg m W)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [periodicCountSeries_coeff, show n ≠ 0 by omega, ↓reduceIte]
    exact_mod_cast KroneckerPeriodicBounds.periodicCount_pos m hm W hne hW n hn
  · apply (KroneckerPeriodicLimit.periodicLog_limit m hm W hne hW).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [KroneckerPeriodicLog.periodicLog, show n ≠ 0 by omega]

/-- Growth identification used in Lemma 6.19 for noninteger slopes in the run range. -/
theorem profile_rational_periodic (m p q : ℕ) (hm : 3 ≤ m) (hq : 1 < q)
    (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q < (KroneckerCurrentMechanicalNotation.Mrun m : ℝ)) :
    profile m hm ((p : ℝ) / q) = periodicGrowth m (rationalPeriod p q) / (q : ℝ) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hhiR : (p : ℝ) / q < (m : ℝ) - 1 := by
    have hbound : (KroneckerCurrentMechanicalNotation.Mrun m : ℝ) ≤ (m - 1 : ℕ) := by
      exact_mod_cast KroneckerCurrentMechanicalNotation.Mrun_le_sub_one m hm
    simpa only [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      using lt_of_lt_of_le hhi hbound
  have hr : (p : ℝ) / q ∈ interval m :=
    ⟨((lowerRoot_lt_one hmR).trans hlo).le,
      (hhiR.trans (upperRoot_gt_m_sub_one hmR)).le⟩
  obtain ⟨x, hx, hs⟩ := dimension_sequence m hm _ hr
  apply tendsto_nhds_unique
    (KroneckerLogic.jointLimit_sequence _ _ _ (profile_joint m hm _ hr) x hx hs)
  exact KroneckerLogic.jointLimit_sequence _ _ _
    (KroneckerManuscriptLimitStatements.rational_manuscript m p q hm hq hc hlo hhi) x hx hs

/-- The series used in Lemma 6.21: exponents are multiples of p+q and the constant
coefficient is zero. -/
def rationalEdgeSeries (m p q : ℕ) (hq : 0 < q) : PowerSeries ℚ :=
  PowerSeries.expand (p + q) (by omega) (periodicCountSeries m (rationalPeriod p q))

theorem rationalEdgeSeries_nonneg (m p q : ℕ) (hq : 0 < q) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (rationalEdgeSeries m p q hq) :=
  coeff_expand_nonneg _ (p + q) (by omega) (periodicCountSeries_nonneg m _) n

theorem rationalEdgeSeries_coeff_period (m p q : ℕ) (hq : 0 < q) (n : ℕ) :
    PowerSeries.coeff ((p + q) * n) (rationalEdgeSeries m p q hq) =
      if n = 0 then 0 else (periodicCount m (rationalPeriod p q) n : ℚ) := by
  simp only [rationalEdgeSeries, PowerSeries.coeff_expand_mul, periodicCountSeries_coeff]

/-- The sparse coefficients are the original natural-valued connected
coloring counts on powers of the canonical rational path. -/
theorem rationalEdgeSeries_coeff_connected (m p q : ℕ) (hq : 0 < q) (n : ℕ)
    (o : KroneckerPaperPaths.LatticePoint) :
    PowerSeries.coeff ((p + q) * n) (rationalEdgeSeries m p q hq) =
      (KroneckerNaturalPathGradings.connectedCount m
        (KroneckerPaperPaths.power (KroneckerPaperPaths.runPath (rationalPeriod p q) o) n) 0 : ℚ) := by
  rw [rationalEdgeSeries_coeff_period,
    KroneckerNaturalPathGradings.connectedCount_eq_bounded,
    KroneckerPaperPathGradings.connectedCount_power_runPath]
  split_ifs with hn
  · simp [hn, periodicCount_zero]
  · rfl

theorem rationalEdgeSeries_coeff_other (m p q : ℕ) (hq : 0 < q) (n : ℕ)
    (hn : ¬ (p + q) ∣ n) : PowerSeries.coeff n (rationalEdgeSeries m p q hq) = 0 :=
  PowerSeries.coeff_expand_of_not_dvd _ _ _ hn

/-- Lemma 6.21. Zero is a multiple of p + q, so the
off-period coefficient theorem alone does not handle the constant term. -/
theorem rationalEdgeSeries_coeff_zero (m p q : ℕ) (hq : 0 < q) :
    PowerSeries.coeff 0 (rationalEdgeSeries m p q hq) = 0 := by
  have h := rationalEdgeSeries_coeff_period m p q hq 0
  rw [Nat.mul_zero] at h
  exact h

/-- Lemma 6.21, Claim 1, when q > 1 and the slope lies strictly between one and the run bound. -/
theorem rationalEdgeSeries_radius (m p q : ℕ) (hm : 3 ≤ m) (hq : 1 < q)
    (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q < (KroneckerCurrentMechanicalNotation.Mrun m : ℝ)) :
    PositiveRadius (rationalEdgeSeries m p q (by omega))
      (Real.exp (-(q : ℝ) * profile m hm ((p : ℝ) / q) / (p + q : ℕ))) := by
  have hbound : (KroneckerCurrentMechanicalNotation.Mrun m : ℝ) ≤ (m - 1 : ℕ) := by
    exact_mod_cast KroneckerCurrentMechanicalNotation.Mrun_le_sub_one m hm
  have hg := periodicCountSeries_radius m hm (rationalPeriod p q)
    (rationalPeriod_nonempty p q (by omega))
    (rationalPeriod_legal p q (m - 1) hlo.le (hhi.le.trans hbound))
  have he : -(q : ℝ) * profile m hm ((p : ℝ) / q) =
      -periodicGrowth m (rationalPeriod p q) := by
    rw [profile_rational_periodic m p q hm hq hc hlo hhi]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    field_simp
  rw [he]
  exact hg.expand (p + q) (by omega)

/-- Once the counting identification establishes series algebraicity, its
radius yields algebraicity of exp(F_m(p/q)) at the noninteger rational slope p/q. -/
theorem exp_profile_algebraic_of_edgeSeries (ar : AlgebraicRadius)
    (m p q : ℕ) (hm : 3 ≤ m) (hq : 1 < q)
    (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q < (KroneckerCurrentMechanicalNotation.Mrun m : ℝ))
    (ha : IsAlgebraic (Polynomial ℚ) (rationalEdgeSeries m p q (by omega))) :
    IsAlgebraic ℚ (Real.exp (profile m hm ((p : ℝ) / q))) :=
  exp_algebraic_of_series ar q (p + q) (by omega) (by omega) ha
    (rationalEdgeSeries_nonneg m p q (by omega))
    (rationalEdgeSeries_radius m p q hm hq hc hlo hhi) rfl

end KroneckerAlgebraic
