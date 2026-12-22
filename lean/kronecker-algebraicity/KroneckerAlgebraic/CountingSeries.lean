import KroneckerAlgebraic.CountingRecurrence
/-! The counting recurrences of Lemma 4.7 as equations of formal series. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack

@[simp] theorem deltaIter_zero (k : ℕ) : deltaIter k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [deltaIter, ih]

@[simp] theorem balanceOperator_zero (m : ℕ) : balanceOperator m 0 = 0 := by
  simp [balanceOperator]

/-- Reindexing the finite length splits as the usual Cauchy-product antidiagonal. -/
theorem sum_lengthSplit {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ → M) :
    (∑ p : LengthSplit n, f p.val) = ∑ p ∈ Finset.antidiagonal n, f p := by
  let e : LengthSplit n ≃ ↥(Finset.antidiagonal n) :=
    { toFun := fun p => ⟨p.val, Finset.mem_antidiagonal.mpr p.property⟩
      invFun := fun p => ⟨p.val, Finset.mem_antidiagonal.mp p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p : ↥(Finset.antidiagonal n), f p.val :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort _ f

theorem sum_childSplit_zero {M : Type} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    (∑ p : ChildSplit 0, f p.val) = 0 := by
  have : IsEmpty (ChildSplit 0) := ⟨fun p => by have := p.property; omega⟩
  simp

theorem sum_childSplit_succ {M : Type} [AddCommMonoid M] (d : ℕ) (f : ℕ × ℕ → M) :
    (∑ p : ChildSplit (d + 1), f p.val) = ∑ p ∈ Finset.antidiagonal d, f p := by
  let e : ChildSplit (d + 1) ≃ LengthSplit d :=
    Equiv.subtypeEquivRight (fun _ => by omega)
  rw [← sum_lengthSplit]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem rDebtSeries_zero_constant {m j L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    PowerSeries.coeff 0 (rDebtSeries m j W a b) = 0 := by simp [rDebtSeries]

@[simp] theorem rDebtSeries_constantCoeff {m j L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    PowerSeries.constantCoeff (rDebtSeries m j W a b) = 0 := by
  simp [rDebtSeries]

theorem rDebtSeries_zero_of_debt {m j L : ℕ} (hj : m < j) (W : Fin L → Bool) (a b : Fin L) :
    rDebtSeries m j W a b = 0 := by
  ext n d
  rw [rDebtSeries_coeff]
  have : IsEmpty (RDebtColGrPathWords m j d W a b n) := ⟨by
    intro w
    have hp : Partial m (w.val.map ColoredEdge.edge) j d := by
      simpa only [IsRDebtColGrPath, show j ≠ 0 by omega, ↓reduceIte] using w.property.2.2
    have hm := partial_colored_debt_le hp
    omega⟩
  simp [rDebtCount]

def verticalSeries {L : ℕ} (m j : ℕ) (W : Fin L → Bool) (a b : Fin L) : BalanceSeries :=
  ∑ c : Fin L, balanceOperator m (rDebtSeries m j W a c) *
    PowerSeries.C (Polynomial.C (cycleMatrix W false c b))

theorem verticalSeries_coeff {m j n d L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    (PowerSeries.coeff n (verticalSeries m j W a b)).coeff d =
      ((∑ k : Fin (m + 1), ∑ c : Fin L,
        rDebtCount m j W a c n (d + k.val) *
          (m.choose k.val * cycleIndicator W false c b) : ℕ) : ℚ) := by
  simp only [verticalSeries, map_sum, PowerSeries.coeff_mul_C,
    Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, coeff_balanceOperator, rDebtSeries_coeff,
    Nat.cast_sum, Nat.cast_mul, cast_cycleIndicator]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ c : Fin L,
    (rDebtCount m j W a c n (d + k) : ℚ) *
      ((m.choose k : ℚ) * cycleMatrix W false c b)) (m + 1)]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro c hc
  ring

/-- Lemma 4.7, Claim 2. The equation for root debt zero. -/
theorem rDebtSeries_completed {m L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    rDebtSeries m 0 W a b = edgeVariable * verticalSeries m 1 W a b := by
  ext n d
  cases n with
  | zero => simp [rDebtSeries_zero_constant, edgeVariable]
  | succ n =>
    simp only [edgeVariable, PowerSeries.coeff_succ_X_mul, rDebtSeries_coeff,
      verticalSeries_coeff, rDebtCount_completed]

def horizontalSeries {L : ℕ} (m j : ℕ) (W : Fin L → Bool) (a b : Fin L) : BalanceSeries :=
  ∑ c : Fin L, balanceVariable * rDebtSeries m j W a c *
    PowerSeries.C (Polynomial.C (cycleMatrix W true c b))

def childSeries {L : ℕ} (m j : ℕ) (W : Fin L → Bool) (a b : Fin L) : BalanceSeries :=
  ∑ c : Fin L, balanceVariable * rDebtSeries m j W a c * rDebtSeries m 0 W c b

theorem horizontalSeries_coeff {m j n d L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    (PowerSeries.coeff n (horizontalSeries m j W a b)).coeff d =
      ((if 0 < d then ∑ c : Fin L, rDebtCount m j W a c n (d - 1) *
        cycleIndicator W true c b else 0 : ℕ) : ℚ) := by
  cases d with
  | zero =>
    simp [horizontalSeries, balanceVariable, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_C_mul]
  | succ d =>
    simp only [horizontalSeries, balanceVariable, map_sum, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_mul, rDebtSeries_coeff, Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_sum, Nat.cast_mul, cast_cycleIndicator]

theorem childSeries_coeff {m j n d L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    (PowerSeries.coeff n (childSeries m j W a b)).coeff d =
      ((∑ bc : ChildSplit d, ∑ l : LengthSplit n, ∑ c : Fin L,
        rDebtCount m j W a c l.val.1 bc.val.1 *
          rDebtCount m 0 W c b l.val.2 bc.val.2 : ℕ) : ℚ) := by
  cases d with
  | zero =>
    have : IsEmpty (ChildSplit 0) := ⟨fun p => by have := p.property; omega⟩
    simp only [childSeries, balanceVariable, mul_assoc, map_sum, Polynomial.finsetSum_coeff,
      PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul_zero, Finset.sum_const_zero, Nat.cast_zero,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ d =>
    have hs : (∑ bc : ChildSplit (d + 1), ∑ l : LengthSplit n, ∑ c : Fin L,
        rDebtCount m j W a c l.val.1 bc.val.1 * rDebtCount m 0 W c b l.val.2 bc.val.2) =
        ∑ bc ∈ Finset.antidiagonal d, ∑ l ∈ Finset.antidiagonal n, ∑ c : Fin L,
          rDebtCount m j W a c l.1 bc.1 * rDebtCount m 0 W c b l.2 bc.2 := by
      rw [sum_childSplit_succ d (fun bc => ∑ l : LengthSplit n, ∑ c : Fin L,
        rDebtCount m j W a c l.val.1 bc.1 * rDebtCount m 0 W c b l.val.2 bc.2)]
      apply Finset.sum_congr rfl
      intro bc hbc
      exact sum_lengthSplit n (fun l => ∑ c : Fin L,
        rDebtCount m j W a c l.1 bc.1 * rDebtCount m 0 W c b l.2 bc.2)
    rw [hs]
    simp only [childSeries, balanceVariable, mul_assoc, map_sum, Polynomial.finsetSum_coeff,
      PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul]
    simp only [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul, rDebtSeries_coeff, Nat.cast_sum, Nat.cast_mul]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    exact Finset.sum_comm

/-- Lemma 4.7, Claim 1. The recurrence for positive debt before substituting the equation for root debt zero. -/
theorem rDebtSeries_partial {m j L : ℕ} (hj : 0 < j) (hjm : j ≤ m)
    (W : Fin L → Bool) (a b : Fin L) :
    rDebtSeries m j W a b = edgeVariable *
      (PowerSeries.C (Polynomial.C ((m.choose j : ℚ) * cycleMatrix W true a b)) +
        horizontalSeries m j W a b + verticalSeries m (j + 1) W a b) +
      childSeries m j W a b := by
  ext n d
  cases n with
  | zero =>
    simp [rDebtSeries_zero_constant, edgeVariable, childSeries, balanceVariable]
  | succ n =>
    simp only [map_add, edgeVariable, PowerSeries.coeff_succ_X_mul,
      Polynomial.coeff_add, rDebtSeries_coeff, horizontalSeries_coeff,
      verticalSeries_coeff, childSeries_coeff, rDebtCount_partial hj hjm,
      Nat.cast_add]
    have hr : (PowerSeries.coeff n
        (PowerSeries.C (Polynomial.C ((m.choose j : ℚ) * cycleMatrix W true a b)))).coeff d =
        ((if n = 0 ∧ d = 0 then m.choose j * cycleIndicator W true a b else 0 : ℕ) : ℚ) := by
      rw [PowerSeries.coeff_C]
      by_cases hn : n = 0 <;> by_cases hd : d = 0 <;>
        simp [hn, hd, Polynomial.coeff_C, cast_cycleIndicator]
    rw [hr]
    ring

end KroneckerAlgebraic
