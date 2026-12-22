import KroneckerAlgebraic.CountingSystem
/-! Matrix and scalar counting equations in Definitions 4.6 and 4.8 and Lemmas 4.7 and 4.9. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
namespace CycleSystem

variable {m L : ℕ}

/-- Definition 4.2(5). Entries of MatBinomDivDiff_m(P_j) AdjMat_N(W).
Equation (4.5) applies the scalar balanceOperator to each entry of P_j. -/
def verticalTerm (W : Fin L → Bool) (P : RDebtCountIdx m L → BalanceSeries)
    (j : Fin (m + 1)) (a b : Fin L) : BalanceSeries :=
  ∑ c : Fin L, balanceOperator m (P (j, a, c)) *
    PowerSeries.C (Polynomial.C (cycleMatrix W false c b))

/-- The term with index m+1 is zero, as stipulated in Definition 4.6. -/
def nextVerticalTerm (W : Fin L → Bool) (P : RDebtCountIdx m L → BalanceSeries)
    (j : Fin (m + 1)) (a b : Fin L) : BalanceSeries :=
  if h : j.val < m then verticalTerm W P ⟨j.val + 1, by omega⟩ a b else 0

/-- Definition 4.6: entries of BinomMatDiscDiff_j(m,W,P).
The child term uses P_0 before the scalar substitution of Definition 4.8. -/
def binomMatDiscDiff (W : Fin L → Bool) (hm : 0 < m)
    (P : RDebtCountIdx m L → BalanceSeries) (i : RDebtCountIdx m L) : BalanceSeries :=
  if i.1.val = 0 then
    edgeVariable * verticalTerm W P ⟨1, by omega⟩ i.2.1 i.2.2
  else
    edgeVariable * PowerSeries.C
      (Polynomial.C ((m.choose i.1.val : ℚ) * cycleMatrix W true i.2.1 i.2.2)) +
    (∑ c : Fin L, P (i.1, i.2.1, c) *
      (edgeVariable * balanceVariable * PowerSeries.C (Polynomial.C (cycleMatrix W true c i.2.2)) +
        balanceVariable * P (⟨0, by omega⟩, c, i.2.2))) +
    edgeVariable * nextVerticalTerm W P i.1 i.2.1 i.2.2

/-- Definition 4.6: the original matrix recurrences, written entrywise.
The child term contains P_0 before the scalar substitution. -/
def SatisfiesRecurrences (W : Fin L → Bool) (hm : 0 < m)
    (P : RDebtCountIdx m L → BalanceSeries) : Prop :=
  (∀ a b, P (⟨0, by omega⟩, a, b) =
    edgeVariable * verticalTerm W P ⟨1, by omega⟩ a b) ∧
  (∀ (j : Fin (m + 1)), j.val ≠ 0 → ∀ a b,
    P (j, a, b) =
      edgeVariable * PowerSeries.C (Polynomial.C ((m.choose j.val : ℚ) * cycleMatrix W true a b)) +
      (∑ c : Fin L, P (j, a, c) *
        (edgeVariable * balanceVariable * PowerSeries.C (Polynomial.C (cycleMatrix W true c b)) +
          balanceVariable * P (⟨0, by omega⟩, c, b))) +
      edgeVariable * nextVerticalTerm W P j a b)

/-- The original recurrence predicate is precisely the named matrix system. -/
theorem satisfiesRecurrences_iff_binomMatDiscDiff (W : Fin L → Bool) (hm : 0 < m)
    (P : RDebtCountIdx m L → BalanceSeries) :
    SatisfiesRecurrences W hm P ↔ ∀ i, P i = binomMatDiscDiff W hm P i := by
  constructor
  · intro hP
    rintro ⟨j, a, b⟩
    by_cases hj : j.val = 0
    · have he : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [he]
      simpa only [binomMatDiscDiff, ↓reduceIte] using hP.1 a b
    · simpa only [binomMatDiscDiff, hj, ↓reduceIte] using hP.2 j hj a b
  · intro hP
    refine ⟨?_, ?_⟩
    · intro a b
      simpa only [binomMatDiscDiff, ↓reduceIte] using hP (⟨0, by omega⟩, a, b)
    · intro j hj a b
      simpa only [binomMatDiscDiff, hj, ↓reduceIte] using hP (j, a, b)

private theorem recurrence_rhs (W : Fin L → Bool) (hm : 0 < m)
    (P : RDebtCountIdx m L → BalanceSeries)
    (hzero : ∀ a b, P (⟨0, by omega⟩, a, b) =
      edgeVariable * verticalTerm W P ⟨1, by omega⟩ a b)
    (j : Fin (m + 1)) (hj : j.val ≠ 0) (a b : Fin L) :
    edgeVariable * PowerSeries.C (Polynomial.C ((m.choose j.val : ℚ) * cycleMatrix W true a b)) +
      (∑ c : Fin L, P (j, a, c) *
        (edgeVariable * balanceVariable * PowerSeries.C (Polynomial.C (cycleMatrix W true c b)) +
          balanceVariable * P (⟨0, by omega⟩, c, b))) +
      edgeVariable * nextVerticalTerm W P j a b =
      edgeVariable * (rhs W hm (j, a, b)).eval P := by
  have heval : (rhs W hm (j, a, b)).eval P =
      PowerSeries.C (Polynomial.C ((m.choose j.val : ℚ) * cycleMatrix W true a b)) +
      (∑ c : Fin L, balanceVariable * P (j, a, c) *
        PowerSeries.C (Polynomial.C (cycleMatrix W true c b))) +
      (∑ c : Fin L, balanceVariable * P (j, a, c) * verticalTerm W P ⟨1, by omega⟩ c b) +
      nextVerticalTerm W P j a b := by
    simp only [rhs, hj, ↓reduceIte, child, CatalyticExpr.eval_add,
      CatalyticExpr.eval_sum, ← List.ofFn_eq_map, List.sum_ofFn,
      unknown, CatalyticExpr.eval, deltaIter, eval_linear]
    by_cases hjm : j.val < m <;>
      simp [hjm, nextVerticalTerm, verticalTerm, eval_linear, balanceVariable]
  rw [heval]
  simp_rw [hzero]
  have hsum :
      (∑ c : Fin L, P (j, a, c) *
        (edgeVariable * balanceVariable * PowerSeries.C (Polynomial.C (cycleMatrix W true c b)) +
          balanceVariable * (edgeVariable * verticalTerm W P ⟨1, by omega⟩ c b))) =
      edgeVariable * (∑ c : Fin L, balanceVariable * P (j, a, c) *
        PowerSeries.C (Polynomial.C (cycleMatrix W true c b))) +
      edgeVariable * (∑ c : Fin L, balanceVariable * P (j, a, c) *
        verticalTerm W P ⟨1, by omega⟩ c b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  rw [hsum]
  ring

/-- Lemma 4.9, Claim 1: every solution of the matrix recurrences satisfies
its scalar polynomial equations. No algebraicity assumption is used. -/
theorem scalar_of_recurrences (W : Fin L → Bool) (hm : 0 < m)
    {P : RDebtCountIdx m L → BalanceSeries} (hP : SatisfiesRecurrences W hm P) :
    SatisfiesSystem (rhs W hm) P := by
  rintro ⟨j, a, b⟩
  by_cases hj : j.val = 0
  · have he : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [he]
    simpa only [rhs, ↓reduceIte, eval_linear, verticalTerm] using hP.1 a b
  · exact (hP.2 j hj a b).trans (recurrence_rhs W hm P hP.1 j hj a b)

/-- Conversely, the scalar equations recover the original matrix recurrences. -/
theorem recurrences_of_scalar (W : Fin L → Bool) (hm : 0 < m)
    {P : RDebtCountIdx m L → BalanceSeries} (hP : SatisfiesSystem (rhs W hm) P) :
    SatisfiesRecurrences W hm P := by
  have hzero := completed_equation W hm P hP
  refine ⟨hzero, ?_⟩
  intro j hj a b
  exact (hP (j, a, b)).trans (recurrence_rhs W hm P hzero j hj a b).symm

/-- Uniqueness of solutions of the matrix recurrences of Definition 4.6. -/
theorem recurrences_unique (W : Fin L → Bool) (hm : 0 < m)
    {P Q : RDebtCountIdx m L → BalanceSeries}
    (hP : SatisfiesRecurrences W hm P) (hQ : SatisfiesRecurrences W hm Q) : P = Q :=
  unique_solution W hm (scalar_of_recurrences W hm hP) (scalar_of_recurrences W hm hQ)

/-- Lemma 4.7, both claims, for the matrix-recurrence predicate. -/
theorem countingSystem_recurrences (W : Fin L → Bool) (hm : 0 < m) :
    SatisfiesRecurrences W hm (countingSystem W) :=
  recurrences_of_scalar W hm (countingSystem_satisfies W hm)

/-- Lemma 4.9, Claim 1, and its converse, using the named operator. -/
theorem binomMatDiscDiff_iff_scalar (W : Fin L → Bool) (hm : 0 < m)
    (P : RDebtCountIdx m L → BalanceSeries) :
    (∀ i, P i = binomMatDiscDiff W hm P i) ↔ SatisfiesSystem (rhs W hm) P := by
  constructor
  · intro hP
    exact scalar_of_recurrences W hm
      ((satisfiesRecurrences_iff_binomMatDiscDiff W hm P).mpr hP)
  · intro hP
    exact (satisfiesRecurrences_iff_binomMatDiscDiff W hm P).mp
      (recurrences_of_scalar W hm hP)

/-- Uniqueness for the named system of Definition 4.6. This is an auxiliary Lean result. -/
theorem binomMatDiscDiff_unique (W : Fin L → Bool) (hm : 0 < m)
    {P Q : RDebtCountIdx m L → BalanceSeries}
    (hP : ∀ i, P i = binomMatDiscDiff W hm P i)
    (hQ : ∀ i, Q i = binomMatDiscDiff W hm Q i) : P = Q :=
  unique_solution W hm ((binomMatDiscDiff_iff_scalar W hm P).mp hP)
    ((binomMatDiscDiff_iff_scalar W hm Q).mp hQ)

/-- Lemma 4.7 (p. 73). For a fixed m and W, i = (j, a, b) selects entry
(a, b) of the equation for debt j. Claim 1 has 1 ≤ j ≤ m and Claim 2 has
j = 0. At j = m, `nextVerticalTerm` implements the convention G_{m+1} = 0. -/
theorem countingSystem_binomMatDiscDiff (W : Fin L → Bool) (hm : 0 < m)
    (i : RDebtCountIdx m L) :
    countingSystem W i = binomMatDiscDiff W hm (countingSystem W) i :=
  (satisfiesRecurrences_iff_binomMatDiscDiff W hm (countingSystem W)).mp
    (countingSystem_recurrences W hm) i

end CycleSystem
end KroneckerAlgebraic
