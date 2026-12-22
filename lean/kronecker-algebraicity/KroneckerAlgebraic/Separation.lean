import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

/-! Proposition 7.1. The Gelfond--Schneider deduction is independent of the counting construction.
The Gelfond--Schneider theorem and the algebraicity of the two values of exp(F_m) are explicit
hypotheses. No algebraicity claim about the coprime slope function F_m is assumed globally. -/
noncomputable section
namespace KroneckerAlgebraic

/-- Real positive-base form of Gelfond--Schneider; Baker, Transcendental Number Theory,
p. 10. The exponent must be both algebraic and irrational.
`PublishedInputs.gelfond_schneider` proves this statement by `TauCeti.transcendental_rpow`,
imported from the Tau Ceti library (https://github.com/TauCetiProject/TauCeti, Apache 2.0). -/
def GelfondSchneider : Prop :=
  ∀ a b : ℝ, 0 < a → a ≠ 1 → IsAlgebraic ℚ a →
    IsAlgebraic ℚ b → Irrational b → ¬ IsAlgebraic ℚ (a ^ b)

/-- Equation (1.3). The quadratic D_m(r). -/
def discriminant (m r : ℝ) : ℝ := m * r - 1 - r ^ 2

/-- Equation (1.5). Normalization of F on the region where D_m is positive. -/
def normalized (m : ℝ) (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  F r / Real.sqrt (discriminant m r)

theorem algebraic_sqrt {x : ℝ} (hx : 0 ≤ x) (ha : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Real.sqrt x) := by
  apply IsAlgebraic.of_pow (n := 2) (by norm_num)
  simpa [Real.sq_sqrt hx] using ha

/-- Equal normalized values force a real power relation between exponentials. -/
theorem exp_eq_rpow_of_normalized_eq {m s t : ℝ} {F : ℝ → ℝ}
    (hs : 0 < discriminant m s) (ht : 0 < discriminant m t)
    (he : normalized m F s = normalized m F t) :
    Real.exp (F t) = Real.exp (F s) ^
      Real.sqrt (discriminant m t / discriminant m s) := by
  have hss := Real.sqrt_pos.2 hs
  have hst := Real.sqrt_pos.2 ht
  have hF : F t = F s * (Real.sqrt (discriminant m t) /
      Real.sqrt (discriminant m s)) := by
    unfold normalized at he
    rw [← mul_div_assoc]
    apply (eq_div_iff hss.ne').2
    have h := (div_eq_div_iff hss.ne' hst.ne').1 he
    exact h.symm
  rw [Real.sqrt_div ht.le, ← Real.exp_mul]
  rw [hF]

/-- Proposition 7.1 with the irrationality of the square root supplied explicitly. -/
theorem normalized_ne_of_algebraic {m s t : ℝ} {F : ℝ → ℝ}
    (gs : GelfondSchneider)
    (hs : 0 < discriminant m s) (ht : 0 < discriminant m t)
    (hF : 0 < F s)
    (hsa : IsAlgebraic ℚ (Real.exp (F s)))
    (hta : IsAlgebraic ℚ (Real.exp (F t)))
    (hba : IsAlgebraic ℚ (Real.sqrt (discriminant m t / discriminant m s)))
    (hbi : Irrational (Real.sqrt (discriminant m t / discriminant m s))) :
    normalized m F s ≠ normalized m F t := by
  intro he
  apply gs (Real.exp (F s)) _ (Real.exp_pos _) _ hsa hba hbi
  · rwa [← exp_eq_rpow_of_normalized_eq hs ht he]
  · exact ne_of_gt (Real.one_lt_exp_iff.2 hF)

/-- Lemma 7.2. The positive square root of the discriminant ratio for m = 3. -/
theorem three_exponent :
    Real.sqrt (discriminant 3 (3 / 2) / discriminant 3 1) =
      Real.sqrt 5 / 2 := by
  norm_num [discriminant, Real.sqrt_div]

theorem three_exponent_irrational :
    Irrational (Real.sqrt (discriminant 3 (3 / 2) / discriminant 3 1)) := by
  rw [three_exponent]
  exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)).div_natCast
    (by norm_num : 2 ≠ 0)

theorem three_separation (F : ℝ → ℝ) (gs : GelfondSchneider)
    (hF : 0 < F 1)
    (h1 : IsAlgebraic ℚ (Real.exp (F 1)))
    (h32 : IsAlgebraic ℚ (Real.exp (F (3 / 2)))) :
    normalized 3 F 1 ≠ normalized 3 F (3 / 2) := by
  apply normalized_ne_of_algebraic gs
    (by norm_num [discriminant]) (by norm_num [discriminant]) hF h1 h32
  · have ha : IsAlgebraic ℚ ((5 / 4 : ℚ) : ℝ) :=
      isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (5 / 4)
    apply algebraic_sqrt (by norm_num [discriminant])
    convert ha using 1; norm_num [discriminant]
  · exact three_exponent_irrational

end KroneckerAlgebraic
