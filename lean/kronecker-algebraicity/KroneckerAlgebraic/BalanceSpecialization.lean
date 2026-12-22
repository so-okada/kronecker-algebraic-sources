import KroneckerAlgebraic.CatalyticSystem
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Algebraic.Integral

set_option autoImplicit false

/-! Lemma 4.5. Algebraicity survives evaluation of the balance variable at zero.
Before specializing an annihilating polynomial, remove its maximal common
power of the balance variable. This prevents a zero polynomial relation. -/
noncomputable section
namespace KroneckerAlgebraic
open Polynomial

def specializeBalancePolynomial : Polynomial (Polynomial ℚ) →+* Polynomial ℚ :=
  Polynomial.mapRingHom (Polynomial.evalRingHom (0 : ℚ))

theorem balance_dvd_of_specialization_zero (P : Polynomial (Polynomial (Polynomial ℚ)))
    (hP : P.map specializeBalancePolynomial = 0) : C (C (X : Polynomial ℚ)) ∣ P := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro n
  apply X_dvd_iff.mpr
  have h := congrArg (fun Q : Polynomial (Polynomial ℚ) => (Q.coeff j).coeff n) hP
  simpa [specializeBalancePolynomial, ← coeff_zero_eq_eval_zero] using h

theorem zeroBalance_algebraMap (p : Polynomial (Polynomial ℚ)) :
    zeroBalance (algebraMap (Polynomial (Polynomial ℚ)) BalanceSeries p) =
      algebraMap (Polynomial ℚ) (PowerSeries ℚ) (specializeBalancePolynomial p) := by
  ext n
  simp [zeroBalance, specializeBalancePolynomial, PowerSeries.algebraMap_apply']

theorem zeroBalance_aeval (f : BalanceSeries) (P : Polynomial (Polynomial (Polynomial ℚ))) :
    zeroBalance (aeval f P) = aeval (zeroBalance f) (P.map specializeBalancePolynomial) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [Polynomial.map_add, map_add, hP, hQ]
  | monomial n p =>
    simp [aeval_monomial, zeroBalance_algebraMap]

/-- Lemma 4.5. Balance-zero specialization of any algebraic series in Q[u][[t]]. -/
theorem zeroBalance_isAlgebraic {f : BalanceSeries}
    (hf : IsAlgebraic (Polynomial (Polynomial ℚ)) f) :
    IsAlgebraic (Polynomial ℚ) (zeroBalance f) := by
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨n, Q, hQ, hPQ⟩ := WfDvdMonoid.max_power_factor' hP
    (show ¬ IsUnit (C (C (X : Polynomial ℚ))) by
      simpa only [isUnit_C] using (not_isUnit_X (R := ℚ)))
  have hu : aeval f (C (C (X : Polynomial ℚ))) ≠ 0 := by
    simp only [aeval_C, PowerSeries.algebraMap_apply', coe_C, PowerSeries.map_C,
      Algebra.algebraMap_self_apply]
    intro h
    have := congrArg (PowerSeries.constantCoeff (R := Polynomial ℚ)) h
    simp at this
  have hQf : aeval f Q = 0 := by
    rw [hPQ, map_mul, map_pow] at hPf
    exact (mul_eq_zero.mp hPf).resolve_left (pow_ne_zero _ hu)
  refine ⟨Q.map specializeBalancePolynomial, ?_, ?_⟩
  · intro h
    exact hQ (balance_dvd_of_specialization_zero Q h)
  · rw [← zeroBalance_aeval, hQf, map_zero]

/-- Regard an algebraic series in Q[[t]] as a series in Q[u][[t]]. -/
theorem map_C_isAlgebraic {f : PowerSeries ℚ}
    (hf : IsAlgebraic (Polynomial ℚ) f) :
    IsAlgebraic (Polynomial (Polynomial ℚ)) (PowerSeries.map Polynomial.C f) := by
  apply hf.ringHom_of_comp_eq
    (Polynomial.mapRingHom (Polynomial.C : ℚ →+* Polynomial ℚ))
    (PowerSeries.map (Polynomial.C : ℚ →+* Polynomial ℚ))
  · exact Polynomial.map_injective _ Polynomial.C_injective
  · apply RingHom.ext
    intro p
    ext n
    simp [RingHom.comp_apply, PowerSeries.algebraMap_apply']

/-- One divided difference preserves algebraicity over Q(t,u). The manuscript does not state this result. -/
theorem delta_isAlgebraic {f : BalanceSeries}
    (hf : IsAlgebraic (Polynomial (Polynomial ℚ)) f) :
    IsAlgebraic (Polynomial (Polynomial ℚ)) (delta f) := by
  have hu : balanceVariable ≠ 0 := by
    intro h
    have hX := congrArg (PowerSeries.constantCoeff (R := Polynomial ℚ)) h
    simp [balanceVariable] at hX
  have hua : IsAlgebraic (Polynomial (Polynomial ℚ)) balanceVariable := by
    simpa [balanceVariable, PowerSeries.algebraMap_apply'] using
      (isAlgebraic_algebraMap (R := Polynomial (Polynomial ℚ))
        (A := BalanceSeries) (Polynomial.C Polynomial.X))
  have hsub := hf.sub (map_C_isAlgebraic (zeroBalance_isAlgebraic hf))
  have heq := delta_identity f
  have hmul : IsAlgebraic (Polynomial (Polynomial ℚ))
      (balanceVariable * delta f) := by
    rw [mul_comm, eq_sub_of_add_eq heq]
    exact hsub
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu) hua hmul

/-- Every iterated divided difference preserves algebraicity over Q(t,u). The manuscript does not state this result. -/
theorem deltaIter_isAlgebraic {f : BalanceSeries}
    (hf : IsAlgebraic (Polynomial (Polynomial ℚ)) f) (k : ℕ) :
    IsAlgebraic (Polynomial (Polynomial ℚ)) (deltaIter k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact delta_isAlgebraic ih

end KroneckerAlgebraic

