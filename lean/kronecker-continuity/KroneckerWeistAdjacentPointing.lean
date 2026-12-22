import KroneckerWeistAdjacentSeriesParameter
import KroneckerWeistAdjacentReduction
import KroneckerWeistAdjacentStackEnumeration

/-! Differentiate the counting series coefficientwise using the Pascal formula. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries
variable {d : ℕ}

def expression (P : Parameter d) : Time :=
  P.F^(d+1) - 1 - (d : Time)*P.q*P.F^(d+1)

theorem pointed_power (P : Parameter d) (hd : 0 < d) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) (expression P) = coeff n (P.F^(d*(d+1))) := by
  let N := d^2*n + d*(d+1)
  have h₁ := fuss_coeff (d^2) (by positivity) P.F P.fuss (n+1) (d+1)
  rw [show d^2*(n+1)+(d+1) = N+1 by unfold N; ring] at h₁
  have hb : (((N+1 : ℕ) : ℝ) * (N.choose n : ℝ)) =
      ((N+1).choose (n+1) : ℝ)*((n+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N n
  have ha : ((n:ℝ)+1)*coeff (n+1) (P.F^(d+1)) =
      ((d:ℝ)+1)*(N.choose n : ℝ) := by
    push_cast at h₁ hb
    apply mul_left_cancel₀ (show (N:ℝ)+1 ≠ 0 by positivity)
    linear_combination ((n:ℝ)+1)*h₁ - ((d:ℝ)+1)*hb
  have h₂ := fuss_coeff (d^2) (by positivity) P.F P.fuss n (d*(d+1))
  change (N:ℝ)*_ = _ * (N.choose n : ℝ) at h₂
  have hN : (N:ℝ) = (d:ℝ)^2*n+d*(d+1) := by unfold N; push_cast; rfl
  rw [hN, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₂
  have hQ : (d:Time)*P.q*P.F^(d+1) = (d:Time)*(X*P.F^(d*(d+1))) := by
    rw [P.eqQ, mul_assoc, mul_assoc, ← pow_add,
      show d^2-1+(d+1)=d*(d+1) by
        rw [show d*(d+1)=d^2+d by ring]
        have : 1 ≤ d^2 := by nlinarith
        omega]
  rw [expression, hQ, map_sub, map_sub, coeff_one, ite_eq_right (by omega),
    sub_zero, coeff_natCast_mul, coeff_succ_X_mul]
  apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 by positivity)
  linear_combination (d:ℝ)*ha - h₂

theorem pointed_of_forest (P : Parameter d) (hd : 0 < d) (D : Bal)
    (hD : Forest (d+1) D) (h₁ : coeff 1 D = ((d+1 : ℕ) : Time)*expression P) (n : ℕ) :
    ((n : ℝ)+1) * count (d+1) (n+1) =
      ((d+1 : ℕ) : ℝ) * coeff n (P.F^(d*(d+1))) := by
  rw [stack_count (d+1) D (by omega) hD n, h₁, coeff_natCast_mul, mul_left_comm,
    pointed_power P hd]

end WeistAdjacent
