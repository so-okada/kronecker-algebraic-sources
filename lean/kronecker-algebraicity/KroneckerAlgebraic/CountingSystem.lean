import KroneckerAlgebraic.CountingSeries
/-! The literal counts solve the scalar system of Definition 4.8 (Lemmas 4.7 and 4.9). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic

/-- Substituting completed children extracts the common edge variable. -/
theorem childSeries_substitute {m j L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    childSeries m j W a b = edgeVariable * ∑ c : Fin L,
      balanceVariable * rDebtSeries m j W a c * verticalSeries m 1 W c b := by
  unfold childSeries
  simp_rw [rDebtSeries_completed]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

/-- The counting matrices in Lemma 4.7 satisfy the scalar equations
of Lemma 4.9, Claim 1. -/
theorem countingSystem_satisfies {m L : ℕ} (W : Fin L → Bool) (hm : 0 < m) :
    SatisfiesSystem (CycleSystem.rhs W hm) (countingSystem W) := by
  rintro ⟨j, a, b⟩
  by_cases hj : j.val = 0
  · change rDebtSeries m j.val W a b = _
    rw [hj, rDebtSeries_completed]
    simp only [CycleSystem.rhs, hj, ↓reduceIte, CycleSystem.eval_linear,
      countingSystem, verticalSeries]
  · have hp := rDebtSeries_partial (show 0 < j.val by omega) (Nat.le_of_lt_succ j.isLt) W a b
    rw [childSeries_substitute] at hp
    simp only [CycleSystem.rhs, hj, ↓reduceIte, CycleSystem.child,
      CatalyticExpr.eval_add, CatalyticExpr.eval_sum, ← List.ofFn_eq_map, List.sum_ofFn,
      CycleSystem.unknown, CycleSystem.eval_linear, CatalyticExpr.eval, deltaIter,
      countingSystem]
    by_cases hjm : j.val < m
    · simp only [hjm, ↓reduceDIte, CycleSystem.eval_linear, countingSystem]
      change rDebtSeries m j.val W a b = edgeVariable *
        (PowerSeries.C (Polynomial.C ((m.choose j.val : ℚ) * cycleMatrix W true a b)) +
          horizontalSeries m j.val W a b +
          (∑ c : Fin L, balanceVariable * rDebtSeries m j.val W a c * verticalSeries m 1 W c b) +
          verticalSeries m (j.val + 1) W a b)
      rw [hp]
      ring
    · have hv : verticalSeries m (j.val + 1) W a b = 0 := by
        unfold verticalSeries
        simp [rDebtSeries_zero_of_debt (show m < j.val + 1 by omega)]
      simp only [hjm, ↓reduceDIte, CatalyticExpr.eval_zero]
      change rDebtSeries m j.val W a b = edgeVariable *
        (PowerSeries.C (Polynomial.C ((m.choose j.val : ℚ) * cycleMatrix W true a b)) +
          horizontalSeries m j.val W a b +
          (∑ c : Fin L, balanceVariable * rDebtSeries m j.val W a c * verticalSeries m 1 W c b) + 0)
      rw [hp, hv]
      ring

/-- Every solution of the scalar system equals the literal colored counting series. -/
theorem countingSystem_eq_solution
    {m L : ℕ} (W : Fin L → Bool) (hm : 0 < m)
    {P : RDebtCountIdx m L → BalanceSeries} (hP : SatisfiesSystem (CycleSystem.rhs W hm) P) :
    countingSystem W = P :=
  CycleSystem.unique_solution W hm (countingSystem_satisfies W hm) hP

/-- Lemma 4.9, Claim 2. Each counting entry is algebraic over ℚ[u,t],
assuming the Notarantonio–Yurkevich statement for finite systems. -/
theorem countingSystem_algebraic (ny : NotarantonioYurkevich)
    {m L : ℕ} (W : Fin L → Bool) (hm : 0 < m) (i : RDebtCountIdx m L) :
    IsAlgebraic (Polynomial (Polynomial ℚ)) (countingSystem W i) := by
  exact ny (RDebtCountIdx m L) m (CycleSystem.rhs W hm)
    (countingSystem W) (countingSystem_satisfies W hm) i

end KroneckerAlgebraic
