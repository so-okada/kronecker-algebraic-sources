import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Coefficients of all powers of a Fuss–Catalan series, by two inductions. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries

private theorem pascal_step (p n k N : ℕ) (hp : 0 < p) (hN : N = p*(n+1)+k)
    (A B : ℝ)
    (hA : (N : ℝ)*A = (k : ℝ)*N.choose (n+1))
    (hB : (N : ℝ)*B = ((p+k : ℕ) : ℝ)*N.choose n) :
    ((N+1 : ℕ) : ℝ)*(A+B) = ((k+1 : ℕ) : ℝ)*(N+1).choose (n+1) := by
  have hn : n < N := by nlinarith
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hC : (N.choose (n+1) : ℝ)*((n+1 : ℕ) : ℝ) =
      (N.choose n : ℝ)*((N-n : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N n
  rw [Nat.cast_sub hn.le] at hC
  rw [Nat.choose_succ_succ']
  apply mul_left_cancel₀ hpos
  push_cast at hB hC ⊢
  have h : (N : ℝ) = (p : ℝ)*(n+1)+k := by exact_mod_cast hN
  linear_combination
    ((N : ℝ)+1)*hA + ((N : ℝ)+1)*hB - (p : ℝ)*hC -
      ((N.choose (n+1) : ℝ) + (N.choose n : ℝ))*h

theorem fuss_coeff (p : ℕ) (hp : 0 < p) (F : PowerSeries ℝ)
    (hF : F = 1 + X * F^p) (n k : ℕ) :
    ((p*n+k : ℕ) : ℝ) * coeff n (F^k) =
      (k : ℝ) * (p*n+k).choose n := by
  induction n generalizing k with
  | zero =>
    have h0 : constantCoeff F = 1 := by
      simpa using congrArg (constantCoeff (R := ℝ)) hF
    simp [coeff_zero_eq_constantCoeff_apply, h0]
  | succ n ih =>
    induction k with
    | zero => simp [coeff_one]
    | succ k hk =>
      have hpow : F^(k+1) = F^k + X * F^(p+k) := by
        calc
          _ = F * F^k := pow_succ' F k
          _ = (1 + X * F^p) * F^k := congrArg (fun y => y * F^k) hF
          _ = _ := by rw [pow_add, add_mul, one_mul, mul_assoc]
      rw [hpow, map_add, coeff_succ_X_mul, ← Nat.add_assoc]
      refine pascal_step p n k _ hp rfl _ _ hk ?_
      rw [show p*(n+1)+k = p*n+(p+k) by ring]
      exact ih (p+k)

end WeistAdjacent
