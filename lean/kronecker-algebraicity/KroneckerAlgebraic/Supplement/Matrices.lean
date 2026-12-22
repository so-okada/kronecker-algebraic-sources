import KroneckerAlgebraic.Supplement.SingleBlock

/-! Definition 4.14 and Proposition 4.15 of `kronecker-algebraic.tex`.
The matrix entries are the actual series of Definition 4.1. Entrywise
coefficient comparison uses the colored fiber count of Lemma 4.13. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Supplement

/-- Definition 4.14. The row-zero matrix unit with its one in column z. -/
def rowZeroUnit (m : ℕ) (z : Fin (m+1)) : Matrix (Fin (m+1)) (Fin (m+1)) ℚ :=
  Matrix.of fun a b => if a = 0 ∧ z = b then 1 else 0

/-- The matrix c t^n E_(0,z), with rational entries lifted to Q[u][[t]]. -/
def rowTerm (m n c : ℕ) (z : Fin (m+1)) : Matrix (Fin (m+1)) (Fin (m+1)) BalanceSeries :=
  Matrix.of fun a b =>
    PowerSeries.C (Polynomial.C ((c : ℚ) * rowZeroUnit m z a b)) * PowerSeries.X ^ n

/-- Definition 4.1 on the cycle EN^m. -/
def singleMatrix (m j : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) BalanceSeries :=
  Matrix.of fun a b => rDebtSeries m j (singleCycle m) a b

private theorem term_coeff (m n c h d : ℕ) (z a b : Fin (m+1)) :
    (PowerSeries.coeff h (rowTerm m n c z a b)).coeff d =
      if h = n ∧ d = 0 ∧ a = 0 ∧ z = b then (c : ℚ) else 0 := by
  by_cases he : h = n
  · subst h
    simp [rowTerm, rowZeroUnit, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      Polynomial.coeff_C, ite_and]
  · simp only [rowTerm, Matrix.of_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [he]

private theorem matrix_sum (m j start : ℕ) (hj : j ≤ m)
    (hs : ∀ i : ℕ, start ≤ i ↔ 0 < j+i) :
    singleMatrix m j = ∑ l ∈ Finset.Icc start (m-j),
      rowTerm m (l+1) (m.choose (j+l)) (cycleAdvance 0 (l+1)) := by
  ext a b h d
  simp only [Matrix.sum_apply, singleMatrix, Matrix.of_apply, rDebtSeries_coeff, map_sum,
    Polynomial.finsetSum_coeff, term_coeff]
  cases h with
  | zero =>
    rw [rDebtCount_zero_of_le (Nat.zero_le d)]
    simp
  | succ l =>
    rw [single_count]
    by_cases hl : l ∈ Finset.Icc start (m-j)
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [Finset.mem_Icc, hs] at hl
        have hle : j+l ≤ m := by omega
        simp only [SingleIndex, hl.1, hle, and_true]
        simp [and_comm]
      · intro i _ hne
        simp [Ne.symm hne]
    · have bad : ¬ (SingleIndex m j a b l ∧ d = 0) := by
        rintro ⟨⟨_, _, hpos, hle⟩, _⟩
        exact hl (Finset.mem_Icc.mpr ⟨(hs l).mpr hpos, by omega⟩)
      rw [ite_eq_right bad, Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hne : l ≠ i := by rintro rfl; exact hl hi
      simp [hne]

/-- Proposition 4.15, Claim 1. The last term wraps to column zero and
has coefficient one. The columns for 1 ≤ l < m are l+1. -/
theorem single_matrix_zero (m : ℕ) (hm : 3 ≤ m) :
    singleMatrix m 0 = rowTerm m (m+1) 1 0 +
      ∑ l ∈ Finset.Icc 1 (m-1),
        rowTerm m (l+1) (m.choose l) (cycleAdvance 0 (l+1)) := by
  have hi : Finset.Icc 1 (m-0) = insert m (Finset.Icc 1 (m-1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have he : cycleAdvance (0 : Fin (m+1)) (m+1) = 0 := by
    apply Fin.ext
    simp [cycleAdvance]
  rw [matrix_sum m 0 1 (by omega) (by intro i; omega), hi,
    Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
  simp only [Nat.zero_add, Nat.choose_self, he]

/-- Proposition 4.15, Claim 2. The range includes l=0, also for j=m. -/
theorem single_matrix_positive (m j : ℕ) (hpos : 0 < j) (hj : j ≤ m) :
    singleMatrix m j = ∑ l ∈ Finset.Icc 0 (m-j),
      rowTerm m (l+1) (m.choose (j+l)) (cycleAdvance 0 (l+1)) :=
  matrix_sum m j 0 hj (by intro i; omega)

/-- Proposition 4.15, Claim 3. Specialization at u=0 of the closed entry. -/
theorem single_series (m : ℕ) (hm : 3 ≤ m) :
    zeroBalance (rDebtSeries m 0 (singleCycle m) 0 0) = PowerSeries.X ^ (m+1) := by
  have h := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) BalanceSeries => A 0 0)
    (single_matrix_zero m hm)
  change singleMatrix m 0 0 0 = _ at h
  simp only [Matrix.add_apply, Matrix.sum_apply] at h
  have hz (l : ℕ) (hl : l ∈ Finset.Icc 1 (m-1)) :
      rowTerm m (l+1) (m.choose l) (cycleAdvance 0 (l+1)) 0 0 = 0 := by
    rw [Finset.mem_Icc] at hl
    have hn : cycleAdvance (0 : Fin (m+1)) (l+1) ≠ 0 := by
      intro he
      have hval := congrArg Fin.val he
      simp [cycleAdvance, Nat.mod_eq_of_lt (show l+1 < m+1 by omega)] at hval
    simp [rowTerm, rowZeroUnit, hn]
  rw [Finset.sum_eq_zero hz, add_zero] at h
  change zeroBalance (singleMatrix m 0 0 0) = _
  rw [h]
  simp [rowTerm, rowZeroUnit, zeroBalance]

end KroneckerAlgebraic.Supplement
