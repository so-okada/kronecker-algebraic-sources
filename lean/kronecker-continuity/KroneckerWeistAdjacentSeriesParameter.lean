import KroneckerWeistAdjacentBalanceOperator
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Two applications of coefficient recursion provide the parameters, first
in the size variable and then in the available credit. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries

section
variable {R : Type} [CommRing R]

theorem fixed_series (a : R) (k : ℕ) :
    ∃ F : PowerSeries R, F = 1 + X * (C a * F^k) := by
  let op := fun f : PowerSeries R => 1 + X * (C a * f^k)
  have lift (n : ℕ) (f g : PowerSeries R) (h : X^n ∣ f-g) :
      X^(n+1) ∣ op f - op g := by
    have hd : X^n ∣ f^k - g^k := dvd_trans h (sub_dvd_pow_sub_pow f g k)
    dsimp [op]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hd _)
  let A (n : ℕ) := op^[n] 1
  have stable (n i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) : X^n ∣ A i - A j := by
    induction n generalizing i j with
    | zero => simp
    | succ n ih =>
      cases i with
      | zero => omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simpa only [A, Function.iterate_succ_apply'] using
            lift n (A i) (A j) (ih i j (by omega) (by omega))
  let F : PowerSeries R := mk (fun n => coeff n (A (n+1)))
  have h (n : ℕ) : X^n ∣ F-A n := by
    rw [X_pow_dvd_iff]
    intro i hi
    have h' := X_pow_dvd_iff.mp (stable (i+1) (i+1) n le_rfl hi) i (by omega)
    simpa [F] using h'
  refine ⟨F, ?_⟩
  apply PowerSeries.ext
  intro n
  have hn := X_pow_dvd_iff.mp (lift n F (A n) (h n)) n (by omega)
  rw [map_sub, sub_eq_zero] at hn
  change coeff n F = coeff n (op F)
  rw [hn]
  simp only [F, coeff_mk, A, Function.iterate_succ_apply']

theorem linear_product (a b : PowerSeries R) :
    coeff 1 (a*b) = constantCoeff a * coeff 1 b + coeff 1 a * constantCoeff b := by
  rw [coeff_mul, show Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
  simp

theorem linear_power (a : PowerSeries R) (ha : constantCoeff a = 1) (n : ℕ) :
    coeff 1 (a^n) = (n:R) * coeff 1 a := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ,linear_product,ih,map_pow,ha]
    push_cast
    ring

end

structure Parameter (d : ℕ) where
  F : Time
  q : Time
  fuss : F = 1 + X*F^(d^2)
  eqQ : q = X*F^(d^2-1)
  unitF : (1-q)*F = 1
  nz : q ≠ 0

theorem parameter_exists (d : ℕ) (hd : 0 < d) : Nonempty (Parameter d) := by
  obtain ⟨F,hF⟩ := fixed_series (1 : ℝ) (d^2)
  rw [map_one,one_mul] at hF
  have h0 : constantCoeff F = 1 := by simpa using congrArg (constantCoeff (R:=ℝ)) hF
  have hn : F ≠ 0 := fun e => by simp [e] at h0
  refine ⟨⟨F, X*F^(d^2-1), hF, rfl, ?_, mul_ne_zero X_ne_zero (pow_ne_zero _ hn)⟩⟩
  rw [sub_mul,one_mul,mul_assoc,← pow_succ,Nat.sub_add_cancel (by nlinarith : 1 ≤ d^2)]
  linear_combination hF

theorem Parameter.unit_power {d : ℕ} (P : Parameter d) (n : ℕ) :
    (1-P.q)^n*P.F^n = 1 := by rw [← mul_pow,P.unitF,one_pow]

theorem Parameter.balance {d : ℕ} (P : Parameter d) :
    ∃ w : Bal, w = X * (C (P.F^(d+1)) * (1+C P.q*w)^(d+1)) := by
  obtain ⟨A,hA⟩ := fixed_series (P.q*P.F^(d+1)) (d+1)
  let w : Bal := X*(C (P.F^(d+1))*A^(d+1))
  have he : 1 + C P.q*w = A := by
    rw [map_mul] at hA
    unfold w
    linear_combination -hA
  exact ⟨w,by rw [he]⟩

end WeistAdjacent
