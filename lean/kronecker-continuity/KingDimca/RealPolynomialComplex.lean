import Mathlib.ModelTheory.Algebra.Ring.Definability
import Mathlib.Basic.Complex.BigOperators

/-!
Pairs of real polynomials encode complex-valued polynomial expressions.
Their zero sets are definable in mathlib's first-order language of rings,
with real parameters. This statement does not assert quantifier elimination
or semialgebraic quotient existence.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set
open scoped Classical

/-- Use the existing real field operations for first-order ring semantics. -/
scoped instance realCompatibleRing : FirstOrder.Ring.CompatibleRing ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ

open scoped KingDimcaExperiment

/-- The two real coordinate polynomials of a complex-valued expression. -/
structure RealPolynomialComplex (σ : Type) where
  re : MvPolynomial σ ℝ
  im : MvPolynomial σ ℝ

namespace RealPolynomialComplex

variable {σ : Type}

def eval (P : RealPolynomialComplex σ) (x : σ → ℝ) : ℂ :=
  ⟨MvPolynomial.eval x P.re, MvPolynomial.eval x P.im⟩

def const (z : ℂ) : RealPolynomialComplex σ :=
  ⟨MvPolynomial.C z.re, MvPolynomial.C z.im⟩

def coord (r i : σ) : RealPolynomialComplex σ :=
  ⟨MvPolynomial.X r, MvPolynomial.X i⟩

def sub (P Q : RealPolynomialComplex σ) : RealPolynomialComplex σ :=
  ⟨P.re - Q.re, P.im - Q.im⟩

def mul (P Q : RealPolynomialComplex σ) : RealPolynomialComplex σ :=
  ⟨P.re * Q.re - P.im * Q.im, P.re * Q.im + P.im * Q.re⟩

def sum {δ : Type} [Fintype δ] (P : δ → RealPolynomialComplex σ) :
    RealPolynomialComplex σ := ⟨∑ j, (P j).re, ∑ j, (P j).im⟩

@[simp] theorem eval_const (z : ℂ) (x : σ → ℝ) : (const z).eval x = z := by
  apply Complex.ext <;> simp [eval, const]

@[simp] theorem eval_coord (r i : σ) (x : σ → ℝ) :
    (coord r i).eval x = ⟨x r, x i⟩ := by
  apply Complex.ext <;> simp [eval, coord]

@[simp] theorem eval_sub (P Q : RealPolynomialComplex σ) (x : σ → ℝ) :
    (sub P Q).eval x = P.eval x - Q.eval x := by
  apply Complex.ext <;> simp [eval, sub]

@[simp] theorem eval_mul (P Q : RealPolynomialComplex σ) (x : σ → ℝ) :
    (mul P Q).eval x = P.eval x * Q.eval x := by
  apply Complex.ext <;> simp [eval, mul, Complex.mul_re, Complex.mul_im]

@[simp] theorem eval_sum {δ : Type} [Fintype δ]
    (P : δ → RealPolynomialComplex σ) (x : σ → ℝ) :
    (sum P).eval x = ∑ j, (P j).eval x := by
  apply Complex.ext <;> simp [eval, sum, Complex.re_sum, Complex.im_sum]

theorem eval_zero_iff (P : RealPolynomialComplex σ) (x : σ → ℝ) :
    P.eval x = 0 ↔ MvPolynomial.eval x P.re = 0 ∧ MvPolynomial.eval x P.im = 0 := by
  rw [Complex.ext_iff]
  rfl

/-- Polynomial zero equations are first-order definable over their real coefficients. -/
theorem polynomial_zero_definable (p : MvPolynomial σ ℝ) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
      {x : σ → ℝ | MvPolynomial.eval x p = 0} := by
  have h := (FirstOrder.Ring.mvPolynomial_zeroLocus_definable
    ({p} : Finset (MvPolynomial σ ℝ))).mono (Set.subset_univ _)
  simpa [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval] using h

/-- A complex equation is exactly its two real polynomial equations. -/
theorem zero_definable (P : RealPolynomialComplex σ) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring {x : σ → ℝ | P.eval x = 0} := by
  have heq : {x : σ → ℝ | P.eval x = 0} =
      {x | MvPolynomial.eval x P.re = 0} ∩ {x | MvPolynomial.eval x P.im = 0} := by
    ext x
    exact eval_zero_iff P x
  rw [heq]
  exact (polynomial_zero_definable P.re).inter (polynomial_zero_definable P.im)

end RealPolynomialComplex

end KingDimcaExperiment

#print axioms KingDimcaExperiment.RealPolynomialComplex.zero_definable
