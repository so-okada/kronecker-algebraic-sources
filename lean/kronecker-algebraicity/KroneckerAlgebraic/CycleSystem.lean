import KroneckerAlgebraic.CatalyticSystem
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false

/-! Scalar equations for a labelled cycle (Definition 4.8 and Lemma 4.9).
The manuscript adapts Qiyue Tang’s finite system of discrete differential equations
(§§4–5, https://hexagonmath.org/2610.00645v1) to the continuity paper’s periodic
connected counts. Here the unknowns include every entry of the matrix of root debt zero. -/
noncomputable section
namespace KroneckerAlgebraic

/-- Definition 4.8. Root debt from 0 to m and two zero-based cycle vertices. -/
abbrev RDebtCountIdx (m L : ℕ) := Fin (m + 1) × Fin L × Fin L

/-- Definition 2.20(3)–(4), (2.26)–(2.27). For i : Fin L, W i records the
direction of manuscript edge W_{i.val + 1}. The row indexed by i can have
a nonzero entry only at its successor, including the return to vertex 0.
The integer entries 0 and 1 are viewed in ℚ. -/
def cycleMatrix {L : ℕ} (W : Fin L → Bool) (label : Bool) : Matrix (Fin L) (Fin L) ℚ :=
  fun a b => if W a = label ∧ b.val = (a.val + 1) % L then 1 else 0

namespace CycleSystem
open CatalyticExpr
variable {m L : ℕ}

def unknown (j : Fin (m + 1)) (a b : Fin L) : CatalyticExpr (RDebtCountIdx m L) m :=
  .variable (j, a, b) ⟨0, by omega⟩

def D (j : Fin (m + 1)) (a b : Fin L) : CatalyticExpr (RDebtCountIdx m L) m :=
  sum (List.finRange (m + 1)) fun k =>
    .constant (m.choose k.val) * .variable (j, a, b) k

def linear (N : Matrix (Fin L) (Fin L) ℚ) (j : Fin (m + 1)) (a b : Fin L) :
    CatalyticExpr (RDebtCountIdx m L) m :=
  sum (List.finRange L) fun c => D j a c * .constant (Polynomial.C (N c b))

/-- The two factors in the child term are in traversal order. -/
def child (N : Matrix (Fin L) (Fin L) ℚ) (hm : 0 < m)
    (j : Fin (m + 1)) (a b : Fin L) : CatalyticExpr (RDebtCountIdx m L) m :=
  sum (List.finRange L) fun c =>
    .constant Polynomial.X * unknown j a c * linear N ⟨1, by omega⟩ c b

/-- Definition 4.8. Polynomial part of a scalar equation with the outer factor t removed. -/
def rhs (W : Fin L → Bool) (hm : 0 < m) (i : RDebtCountIdx m L) :
    CatalyticExpr (RDebtCountIdx m L) m :=
  let j := i.1
  let a := i.2.1
  let b := i.2.2
  let E := cycleMatrix W true
  let N := cycleMatrix W false
  if j.val = 0 then linear N ⟨1, by omega⟩ a b
  else
    .constant (Polynomial.C ((m.choose j.val : ℚ) * E a b)) +
    sum (List.finRange L) (fun c =>
      .constant Polynomial.X * unknown j a c * .constant (Polynomial.C (E c b))) +
    child N hm j a b +
    if h : j.val < m then linear N ⟨j.val + 1, by omega⟩ a b else 0

theorem eval_D (P : RDebtCountIdx m L → BalanceSeries)
    (j : Fin (m + 1)) (a b : Fin L) :
    (D j a b).eval P = balanceOperator m (P (j, a, b)) := by
  rw [D, eval_sum, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [eval, map_natCast]
  exact Fin.sum_univ_eq_sum_range
    (fun k => (m.choose k : BalanceSeries) * deltaIter k (P (j, a, b))) (m + 1)

theorem eval_linear (P : RDebtCountIdx m L → BalanceSeries)
    (N : Matrix (Fin L) (Fin L) ℚ) (j : Fin (m + 1)) (a b : Fin L) :
    (linear N j a b).eval P = ∑ c : Fin L,
      balanceOperator m (P (j, a, c)) * PowerSeries.C (Polynomial.C (N c b)) := by
  simp only [linear, eval_sum, ← List.ofFn_eq_map, List.sum_ofFn, eval_D, eval]

/-- Lemma 4.9, Claim 1. The scalar equation for debt zero. -/
theorem completed_equation (W : Fin L → Bool) (hm : 0 < m)
    (P : RDebtCountIdx m L → BalanceSeries) (hP : SatisfiesSystem (rhs W hm) P)
    (a b : Fin L) :
    P (⟨0, by omega⟩, a, b) = edgeVariable * ∑ c : Fin L,
      balanceOperator m (P (⟨1, by omega⟩, a, c)) *
        PowerSeries.C (Polynomial.C (cycleMatrix W false c b)) := by
  rw [hP]
  simp only [rhs, ↓reduceIte, eval_linear]

/-- Lemma 4.9, Claim 1. The scalar equation for positive debt. -/
theorem positive_equation (W : Fin L → Bool) (hm : 0 < m)
    (P : RDebtCountIdx m L → BalanceSeries) (hP : SatisfiesSystem (rhs W hm) P)
    (j : Fin (m + 1)) (hj : j.val ≠ 0) (a b : Fin L) :
    P (j, a, b) = edgeVariable * (
      PowerSeries.C (Polynomial.C ((m.choose j.val : ℚ) * cycleMatrix W true a b)) +
      (∑ c : Fin L, balanceVariable * P (j, a, c) *
        PowerSeries.C (Polynomial.C (cycleMatrix W true c b))) +
      (∑ c : Fin L, balanceVariable * P (j, a, c) *
        ∑ e : Fin L, balanceOperator m (P (⟨1, by omega⟩, c, e)) *
          PowerSeries.C (Polynomial.C (cycleMatrix W false e b))) +
      if h : j.val < m then
        ∑ c : Fin L, balanceOperator m (P (⟨j.val + 1, by omega⟩, a, c)) *
          PowerSeries.C (Polynomial.C (cycleMatrix W false c b)) else 0) := by
  rw [hP]
  simp only [rhs, hj, ↓reduceIte, child, eval_add, eval_sum,
    ← List.ofFn_eq_map, List.sum_ofFn, unknown, eval_linear,
    eval, deltaIter, balanceVariable]
  split_ifs <;> simp [eval_linear]

/-- Algebraic solution of the system in §4 under the Notarantonio–Yurkevich hypothesis. -/
theorem algebraic_solution (ny : NotarantonioYurkevich)
    (W : Fin L → Bool) (hm : 0 < m) :
    ∃ P : RDebtCountIdx m L → BalanceSeries,
      SatisfiesSystem (rhs W hm) P ∧
      ∀ i, IsAlgebraic (Polynomial (Polynomial ℚ)) (P i) :=
  system_has_algebraic_solution ny (rhs W hm)

/-- Uniqueness of solutions of the scalar equations in §4 for any labelled cycle. -/
theorem unique_solution
    (W : Fin L → Bool) (hm : 0 < m)
    {P Q : RDebtCountIdx m L → BalanceSeries}
    (hP : SatisfiesSystem (rhs W hm) P) (hQ : SatisfiesSystem (rhs W hm) Q) : P = Q :=
  system_unique hP hQ

end CycleSystem

/-- The path of Example 2.18 is the period at slope 3/2 in Example 8.3. -/
def ENENN : Fin 5 → Bool := ![true, false, true, false, false]

theorem ENENN_E : cycleMatrix ENENN true =
    !![0,1,0,0,0; 0,0,0,0,0; 0,0,0,1,0; 0,0,0,0,0; 0,0,0,0,0] := by
  decide

theorem ENENN_N : cycleMatrix ENENN false =
    !![0,0,0,0,0; 0,0,1,0,0; 0,0,0,0,0; 0,0,0,0,1; 1,0,0,0,0] := by
  decide

theorem ENENN_unknowns : Fintype.card (RDebtCountIdx 3 5) = 100 := by decide

end KroneckerAlgebraic
