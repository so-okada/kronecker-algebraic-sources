import KroneckerAlgebraic.ColoredPathCounting
import KroneckerAlgebraic.CountingSystem
import KroneckerAlgebraic.BalanceSpecialization
import KroneckerPeriodicWords
import Mathlib.RingTheory.PowerSeries.Expand
/-! Powers of a path and coefficients of the closed cycle series (Lemma 4.10 and Proposition 4.12). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack KroneckerWordCounts KroneckerPeriodicWords

/-- Lemma 4.10, Claim 1. Reading n turns concatenates n copies of the NE path U. -/
theorem cycleShape_path_repetition (U : List Bool) (hU : 0 < U.length) (n : ℕ) :
    cycleShape (listCycle U) ⟨0, hU⟩ (U.length * n) =
      (List.replicate n U).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, cycleShape_add, cycleAdvance_turns, cycleShape_one_turn, ih]
    simp [List.replicate_succ']

/-- Lemma 4.10. Coefficients for every nonempty NE path, without a
restriction to a path encoded by positive vertical run lengths. -/
theorem rDebtCount_closed_path_periods (m : ℕ) (U : List Bool)
    (hU : 0 < U.length) (n : ℕ) :
    rDebtCount m 0 (listCycle U) ⟨0, hU⟩ ⟨0, hU⟩ (U.length * n) 0 =
      pathCount m (List.replicate n U).flatten 0 := by
  have h := rDebtCount_at_endpoint m 0 (U.length * n) (listCycle U) ⟨0, hU⟩
  simpa only [cycleAdvance_turns, cycleShape_path_repetition] using h

/-- Lemma 4.10, Claim 2, and Proposition 4.12, Claim 1. The series of Definition 4.11
has coefficient CtdColCount_{m,0}(U^n) at positive multiples |U|n and zero elsewhere. -/
theorem closedCycleSeries_eq_expand_path (m : ℕ) (U : List Bool)
    (hU : 0 < U.length) :
    zeroBalance (rDebtSeries m 0 (listCycle U) ⟨0, hU⟩ ⟨0, hU⟩) =
      PowerSeries.expand U.length hU.ne'
        (PowerSeries.mk fun n => (pathCount m (List.replicate n U).flatten 0 : ℚ)) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_zeroBalance, rDebtSeries_coeff]
  by_cases hn : U.length ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, rDebtCount_closed_path_periods]
  · rw [rDebtCount_closed_zero hU _ hn, PowerSeries.coeff_expand_of_not_dvd _ _ _ hn]
    rfl

/-- Proposition 4.12, Claim 2. Algebraicity of CtdColSeries_{m,U} for every nonempty NE path U. -/
theorem periodic_path_series_algebraic (ny : NotarantonioYurkevich)
    (m : ℕ) (hm : 0 < m) (U : List Bool) (hU : 0 < U.length) :
    IsAlgebraic (Polynomial ℚ)
      (PowerSeries.expand U.length hU.ne'
        (PowerSeries.mk fun n => (pathCount m (List.replicate n U).flatten 0 : ℚ))) := by
  rw [← closedCycleSeries_eq_expand_path m U hU]
  exact zeroBalance_isAlgebraic
    (countingSystem_algebraic ny (listCycle U) hm (⟨0, by omega⟩, ⟨0, hU⟩, ⟨0, hU⟩))

theorem cycleShape_run_repetition (R : List ℕ) (hR : 0 < (runWord R).length) (n : ℕ) :
    cycleShape (listCycle (runWord R)) ⟨0, hR⟩ ((runWord R).length * n) =
      runWord (repeatRuns R n) := by
  induction n with
  | zero => simp [repeatRuns, runWord]
  | succ n ih =>
    rw [Nat.mul_succ, cycleShape_add, cycleAdvance_turns, cycleShape_one_turn, ih]
    simp [repeatRuns, runWord]

/-- Every binomial color is retained in the closed-cycle/periodic-word count. -/
theorem rDebtCount_closed_periods (m : ℕ) (R : List ℕ)
    (hR : 0 < (runWord R).length) (n : ℕ) :
    rDebtCount m 0 (listCycle (runWord R)) ⟨0, hR⟩ ⟨0, hR⟩
      ((runWord R).length * n) 0 = periodicCount m R n := by
  have h := rDebtCount_at_endpoint m 0 ((runWord R).length * n)
    (listCycle (runWord R)) ⟨0, hR⟩
  simpa only [cycleAdvance_turns, cycleShape_run_repetition, periodicCount, runCount] using h

/-- The entry for root debt zero enumerates all positive repetitions, by edge length. -/
theorem closedCycleSeries_eq_expand (m : ℕ) (R : List ℕ)
    (hR : 0 < (runWord R).length) :
    zeroBalance (rDebtSeries m 0 (listCycle (runWord R)) ⟨0, hR⟩ ⟨0, hR⟩) =
      PowerSeries.expand (runWord R).length hR.ne'
        (PowerSeries.mk fun n => (periodicCount m R n : ℚ)) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_zeroBalance, rDebtSeries_coeff]
  by_cases hn : (runWord R).length ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, rDebtCount_closed_periods]
  · rw [rDebtCount_closed_zero hR _ hn, PowerSeries.coeff_expand_of_not_dvd _ _ _ hn]
    rfl

/-- Algebraicity of the actual edge-count series for any nonempty run word. -/
theorem periodic_edge_series_algebraic (ny : NotarantonioYurkevich)
    (m : ℕ) (hm : 0 < m) (R : List ℕ) (hR : 0 < (runWord R).length) :
    IsAlgebraic (Polynomial ℚ)
      (PowerSeries.expand (runWord R).length hR.ne'
        (PowerSeries.mk fun n => (periodicCount m R n : ℚ))) := by
  rw [← closedCycleSeries_eq_expand m R hR]
  exact zeroBalance_isAlgebraic
    (countingSystem_algebraic ny (listCycle (runWord R)) hm (⟨0, by omega⟩, ⟨0, hR⟩, ⟨0, hR⟩))

end KroneckerAlgebraic

