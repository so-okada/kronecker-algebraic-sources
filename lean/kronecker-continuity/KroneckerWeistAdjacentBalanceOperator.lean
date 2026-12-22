import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! The coefficient of X^s records the available credit above the top baseline.
The coefficient in the inner series records the number of HV pairs. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries

abbrev Time := PowerSeries ℝ
abbrev Bal := PowerSeries Time

def dropLow (d : ℕ) : Bal →ₗ[Time] Bal where
  toFun f := mk (fun i => coeff (i+d) f)
  map_add' f g := by ext i : 1; simp
  map_smul' c f := by ext i : 1; simp

@[simp] theorem coeff_drop (d n : ℕ) (f : Bal) :
    coeff n (dropLow d f) = coeff (n+d) f := by simp [dropLow]

def times (p : Bal) : Module.End Time Bal where
  toFun f := p*f
  map_add' _ _ := mul_add _ _ _
  map_smul' c f := by simp only [RingHom.id_apply, smul_eq_C_mul]; ring

@[simp] theorem times_apply (p f : Bal) : times p f = p*f := rfl

def transfer (d : ℕ) (p : Bal) : Module.End Time Bal :=
  (dropLow d).comp (times p)

theorem transfer_apply (d : ℕ) (p f : Bal) :
    transfer d p f = dropLow d (p*f) := rfl

def totals (m : ℕ) (L : Module.End Time Bal) : Bal :=
  ∑ j ∈ Finset.range m, m.choose (j+1) • (L^j) 1

def stepPoly (m : ℕ) (D : Bal) : Bal := C X * (1+X)^m * D

def closeDebt (m : ℕ) (D : Bal) := transfer (m-1) (stepPoly m D)

def trees (m : ℕ) (D : Bal) := totals m (closeDebt m D)

def Forest (m : ℕ) (D : Bal) : Prop :=
  D = 1 + C X * X * D * trees m D

theorem drop_scale (d : ℕ) (f : Bal) :
    dropLow d (C X * f) = C X * dropLow d f := by
  apply PowerSeries.ext
  intro i
  rw [coeff_drop, coeff_C_mul, coeff_C_mul, coeff_drop]

theorem close_apply (m : ℕ) (D f : Bal) :
    closeDebt m D f = C X * dropLow (m-1) ((1+X)^m * (D*f)) := by
  rw [closeDebt, transfer_apply, stepPoly, mul_assoc, mul_assoc,
    drop_scale]

theorem drop_monomial (d i : ℕ) :
    dropLow d (X^i) = if d ≤ i then X^(i-d) else 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_drop, coeff_X_pow]
  split_ifs <;> simp [coeff_X_pow] <;> omega

theorem single_down (m s : ℕ) (hm : 0 < m) :
    dropLow (m-1) ((1+X)^m * X^s) =
      ∑ j ∈ Finset.range (m+1), m.choose j •
        (if j ≤ s+1 then (X : Bal)^(s+1-j) else 0) := by
  rw [add_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [one_pow, one_mul, mul_right_comm, ← pow_add, mul_comm _ (m.choose j : Bal),
    ← nsmul_eq_mul, map_nsmul, drop_monomial]
  simp only [show (m-1 ≤ m-j+s) ↔ (j ≤ s+1) by omega,
    show m-j+s-(m-1)=s+1-j by omega]

theorem close_rec (m s : ℕ) (D : Bal) (hD : Forest m D) :
    closeDebt m D (X^s) = C X *
      (dropLow (m-1) ((1+X)^m * X^s) +
        closeDebt m D (X^(s+1) * trees m D)) := by
  rw [close_apply, close_apply, ← drop_scale (m-1) ((1+X)^m * (D*(X^(s+1)*trees m D))), ← map_add]
  apply congrArg (fun z : Bal => C X * z)
  apply congrArg (dropLow (m-1))
  calc
    _ = (1+X)^m * ((1+C X*X*D*trees m D)*X^s) :=
      congrArg (fun r : Bal => (1+X)^m * (r*X^s)) hD
    _ = _ := by ring

theorem forest_one (m : ℕ) (D : Bal) (hD : Forest m D) :
    constantCoeff D = 1 := by
  exact (congrArg (constantCoeff (R := Time)) hD).trans (by simp)

theorem forest_linear (m : ℕ) (D : Bal) (hD : Forest m D) :
    coeff 1 D = X * constantCoeff (trees m D) := by
  have hd := forest_one m D hD
  calc
    _ = coeff 1 (1 + X*(C X * D * trees m D)) :=
      congrArg (coeff 1) (Eq.trans hD (by ring))
    _ = _ := by rw [map_add, coeff_one, coeff_succ_X_mul]; simp [hd]

end WeistAdjacent
