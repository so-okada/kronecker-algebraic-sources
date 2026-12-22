import KroneckerAlgebraic.PeriodicWordCounting
import KroneckerAlgebraic.PeriodicRadius
/-! The periodic counting series of Proposition 4.12 for the rational runs of §6. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerWordCounts KroneckerPeriodicWords KroneckerRationalWordRotation

@[simp] theorem periodicCountSeries_eq_mk (m : ℕ) (R : List ℕ) :
    periodicCountSeries m R = PowerSeries.mk fun n => (periodicCount m R n : ℚ) := by
  ext n
  simp only [periodicCountSeries_coeff, PowerSeries.coeff_mk]
  split_ifs with hn
  · simp [hn, periodicCount_zero]
  · rfl

/-- Proposition 4.12, Claim 1, for the canonical rational path of §6. -/
theorem canonical_counting_series (m p q : ℕ) (hq : 0 < q) :
    zeroBalance (rDebtSeries m 0 (listCycle (runWord (rationalPeriod p q)))
      ⟨0, by rw [rationalPeriod_edge_length p q hq]; omega⟩
      ⟨0, by rw [rationalPeriod_edge_length p q hq]; omega⟩) =
      rationalEdgeSeries m p q hq := by
  rw [closedCycleSeries_eq_expand]
  simp only [rationalEdgeSeries, periodicCountSeries_eq_mk, rationalPeriod_edge_length p q hq]

/-- Proposition 4.12, Claim 2, for the edge series used in Lemma 6.21. -/
theorem rationalEdgeSeries_algebraic (ny : NotarantonioYurkevich)
    (m p q : ℕ) (hm : 0 < m) (hq : 0 < q) :
    IsAlgebraic (Polynomial ℚ) (rationalEdgeSeries m p q hq) := by
  have h := periodic_edge_series_algebraic ny m hm (rationalPeriod p q)
    (by rw [rationalPeriod_edge_length p q hq]; omega)
  simpa only [rationalEdgeSeries, periodicCountSeries_eq_mk,
    rationalPeriod_edge_length p q hq] using h

end KroneckerAlgebraic
