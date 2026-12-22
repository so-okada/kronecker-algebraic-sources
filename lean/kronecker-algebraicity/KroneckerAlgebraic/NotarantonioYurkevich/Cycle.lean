import KroneckerAlgebraic.NotarantonioYurkevich.Reduction
import KroneckerAlgebraic.CycleSystem

/-!
# Weighted reduction for the cycle equations of Definition 4.8

For `KroneckerAlgebraic.CycleSystem.rhs` (Definition 4.8) the weight is at
most `m`, even in the product indexing a child. Thus the substitution
`t = x^(m + 1)` works uniformly in the cycle length. This module verifies
the bound in §2 of the project's 16 December 2026 proof plan.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY
open KroneckerAlgebraic.CycleSystem

variable {m L : ℕ}

private theorem weight_sum {ι α : Type} {k b : ℕ} (xs : List α) (f : α → CatalyticExpr ι k)
    (h : ∀ a, weight (f a) ≤ b) : weight (CatalyticExpr.sum xs f) ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact max_le (h x) ih

private theorem weight_D (j : Fin (m + 1)) (a c : Fin L) : weight (D j a c) ≤ m := by
  apply weight_sum
  intro k
  change 0 + k.val ≤ m
  exact (zero_add k.val).le.trans (Nat.le_of_lt_succ k.isLt)

private theorem weight_linear (N : Matrix (Fin L) (Fin L) ℚ)
    (j : Fin (m + 1)) (a b : Fin L) : weight (linear N j a b) ≤ m := by
  apply weight_sum
  intro c
  exact weight_D j a c

private theorem weight_child (N : Matrix (Fin L) (Fin L) ℚ) (hm : 0 < m)
    (j : Fin (m + 1)) (a b : Fin L) : weight (child N hm j a b) ≤ m := by
  apply weight_sum
  intro c
  change 0 + weight (linear N ⟨1, by omega⟩ c b) ≤ m
  rw [zero_add]
  exact weight_linear _ _ _ _

/-- The right-hand sides of Definition 4.8 have divided-difference weight at most `m`. -/
theorem weight_rhs (W : Fin L → Bool) (hm : 0 < m) (i : RDebtCountIdx m L) :
    weight (rhs W hm i) ≤ m := by
  rcases i with ⟨j, a, b⟩
  unfold rhs
  dsimp only
  split
  · exact weight_linear _ _ _ _
  · refine max_le (max_le (max_le (Nat.zero_le _) ?_) (weight_child _ hm _ _ _)) ?_
    · apply weight_sum
      intro c
      exact Nat.zero_le _
    · split
      · exact weight_linear _ _ _ _
      · exact Nat.zero_le _

/-- Every cycle solution lifts using `t = x^(m + 1)`. -/
theorem cycle_lift (W : Fin L → Bool) (hm : 0 < m)
    {F : RDebtCountIdx m L → BalanceSeries} (h : SatisfiesSystem (rhs W hm) F) :
    SatisfiesSystem (auxSystem m (rhs W hm)) (liftFamily m F) :=
  lift_satisfies m _ _ (weight_rhs W hm) h

/-- Number of auxiliary components, including the variable storing `x`. -/
theorem cycle_lift_card (m L : ℕ) :
    Fintype.card (Aux (RDebtCountIdx m L) m) = (m + 1) ^ 2 * L ^ 2 + 1 := by
  simp [Aux, RDebtCountIdx]
  ring

end KroneckerAlgebraic.NY
