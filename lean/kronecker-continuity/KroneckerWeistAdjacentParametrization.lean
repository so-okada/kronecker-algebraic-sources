import KroneckerWeistAdjacentRationalSolution
import KroneckerWeistAdjacentElimination

/-! A common zero of the two Sylvester polynomials, and the resulting count. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WeistAdjacent
open PowerSeries
variable {d : ℕ}

theorem Parameter.factor_ne (P : Parameter d) : Boundary.factor (d+1) P.q ≠ 0 := by
  have h : 1-P.q ≠ 0 := by
    intro e
    have H := P.unitF
    rw [e,zero_mul] at H
    exact zero_ne_one H
  unfold Boundary.factor
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero (pow_ne_zero _ h) P.nz))

theorem Parameter.cancellation (P : Parameter d) (hd : 0 < d) :
    (1-P.q)^(d+1) * X * (P.F^(d+1))^d = P.q := by
  have hh : (d+1)*d = (d+1)+(d^2-1) := by
    have : 1 ≤ d^2 := by nlinarith
    rw [show (d+1)*d = d^2+d by ring]
    omega
  rw [← pow_mul, hh, pow_add P.F (d+1) (d^2-1), mul_right_comm _ X, ← mul_assoc,
    P.unit_power, one_mul, mul_comm, ← P.eqQ]

theorem Solution.root_left {P : Parameter d} (S : Solution P) :
    (X : Bal)*C P.q*(1+C P.q*S.w)^(d+1) = (1-C P.q)^(d+1)*(C P.q*S.w) := by
  have he : (1-C P.q : Bal)^(d+1)*C (P.F^(d+1)) = 1 := by
    simpa only [map_mul,map_pow,map_sub,map_one] using
      congrArg (C : Time →+* Bal) (P.unit_power (d+1))
  calc
    _ = (1-C P.q)^(d+1)*(C P.q*(X*(C (P.F^(d+1))*(1+C P.q*S.w)^(d+1)))) := by
      linear_combination -X*C P.q*(1+C P.q*S.w)^(d+1)*he
    _ = _ := by rw [← S.hw]

theorem Solution.root_right {P : Parameter d} (S : Solution P) (hd : 0 < d) :
    (X : Bal)^d*(C P.q*S.w+C P.q)^(d+1) =
      (1-C P.q)^(d+1)*stepPoly (d+1) S.D*(C P.q*S.w)^d := by
  have h : (1-C P.q : Bal)^(d+1)*C X*(C (P.F^(d+1)))^d = C P.q := by
    simpa only [map_pow, map_one, map_sub, map_mul]
      using congrArg (C : Time →+* Bal) (P.cancellation hd)
  let A := 1+C P.q*S.w
  let M := S.D*((1+X)*A^d)^(d+1)
  calc
    _ = X^d * ((C P.q)^d * C P.q * M) := by
      unfold M A
      rw [S.hD,show C P.q*S.w+C P.q = C P.q*(1+S.w) by ring,mul_pow,pow_succ (C P.q) d]
    _ = X^d * ((C P.q)^d * ((1-C P.q)^(d+1)*C X*(C (P.F^(d+1)))^d) * M) := by rw [h]
    _ = _ := by
      unfold M A stepPoly
      conv_rhs => arg 2; arg 1; arg 2; rw [S.hw]
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm d (d+1)]
      ring

theorem Solution.forest {P : Parameter d} (S : Solution P) (hd : 0 < d) :
    Forest (d+1) S.D :=
  forest_of_kernel hd S.D S.E _ P.factor_ne S.hE S.h₀
    (kernel_of_root d hd P.q _ _ S.root_left (S.root_right hd))

/-- One generating series works simultaneously in every degree, including zero. -/
theorem pointed_series (m : ℕ) (hm : 3 ≤ m) :
    ∃ F : Time, F = 1 + X * F^((m-1)^2) ∧
      ∀ n : ℕ, ((n : ℝ)+1) * count m (n+1) =
        (m : ℝ) * coeff n (F^((m-1)*m)) := by
  cases m with
  | zero => omega
  | succ d =>
    have hd : 0 < d := by omega
    obtain ⟨P⟩ := parameter_exists d hd
    obtain ⟨S⟩ := solution_exists P
    exact ⟨P.F, P.fuss, pointed_of_forest P hd S.D (S.forest hd) S.linear⟩

theorem pointed (m n : ℕ) (hm : 3 ≤ m) : Pointed m n := by
  obtain ⟨F, hF, h⟩ := pointed_series m hm
  exact ⟨F, hF, h n⟩

end WeistAdjacent
