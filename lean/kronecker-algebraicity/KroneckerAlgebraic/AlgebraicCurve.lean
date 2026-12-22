import KroneckerAlgebraic.AlgebraicSpecialization
import KroneckerAlgebraic.AnalyticRoot
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Polynomial.CauchyBound
/-! Polynomial curves, vertical derivatives and local root bounds for Lemma 5.5. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open Polynomial Filter Set
open scoped Topology NNReal

def realSpecialize (A : Polynomial (Polynomial ℚ)) (x : ℝ) : Polynomial ℝ :=
  A.map (aeval x).toRingHom

def realCurve (A : Polynomial (Polynomial ℚ)) (z : ℝ × ℝ) : ℝ :=
  (realSpecialize A z.1).eval z.2

theorem realCurve_analyticAt (A : Polynomial (Polynomial ℚ)) (z : ℝ × ℝ) :
    AnalyticAt ℝ (realCurve A) z := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
    have he : realCurve (A + B) = realCurve A + realCurve B := by
      funext w
      simp [realCurve, realSpecialize]
    rw [he]
    exact hA.add hB
  | monomial n p =>
    have hp : AnalyticAt ℝ (fun z : ℝ × ℝ => aeval z.1 p) z :=
      analyticAt_fst.aeval_polynomial p
    convert hp.mul (analyticAt_snd.pow n) using 1
    funext w
    simp [realCurve, realSpecialize]

theorem realCurve_vertical_derivative (A : Polynomial (Polynomial ℚ)) (ρ h : ℝ) :
    fderiv ℝ (realCurve A) (ρ, h) (0, 1) = (realSpecialize A ρ).derivative.eval h := by
  have hg : HasDerivAt (fun y : ℝ => (ρ, y)) (0, 1) h :=
    (hasDerivAt_const h ρ).prodMk (hasDerivAt_id h)
  have hd := (realCurve_analyticAt A (ρ, h)).differentiableAt.hasFDerivAt.comp_hasDerivAt h hg
  exact hd.unique ((realSpecialize A ρ).hasDerivAt h)

/-- The nonvanishing derivative step of manuscript Lemma 5.5. Lean uses
separability under transcendental specialization instead of constructing the
cleared-denominator Bezout identity explicitly. -/
theorem realCurve_simple_of_transcendental (A : Polynomial (Polynomial ℚ))
    (hA : Irreducible A) (hd : A.natDegree ≠ 0) (ρ h : ℝ)
    (hρ : Transcendental ℚ ρ) (hz : realCurve A (ρ, h) = 0) :
    fderiv ℝ (realCurve A) (ρ, h) (0, 1) ≠ 0 := by
  rw [realCurve_vertical_derivative]
  exact (irreducible_specialization_separable A hA hd ρ hρ).eval₂_derivative_ne_zero
    (RingHom.id ℝ) (by simpa [realCurve, realSpecialize] using hz)

/-- A continuous Cauchy bound on any neighborhood where the leading coefficient
does not vanish. -/
def realRootBound (A : Polynomial (Polynomial ℚ)) (x : ℝ) : ℝ≥0 :=
  (Finset.range A.natDegree).sup (fun n => ‖aeval x (A.coeff n)‖₊) /
    ‖aeval x A.leadingCoeff‖₊ + 1

theorem realRootBound_continuousAt (A : Polynomial (Polynomial ℚ)) (ρ : ℝ)
    (hρ : aeval ρ A.leadingCoeff ≠ 0) : ContinuousAt (realRootBound A) ρ := by
  have hc (p : Polynomial ℚ) : ContinuousAt (fun x : ℝ => aeval x p) ρ :=
    ((analyticAt_id (𝕜 := ℝ)).aeval_polynomial p).continuousAt
  exact ((ContinuousAt.finset_sup_apply (fun n _ => (hc (A.coeff n)).nnNorm)).div
    (hc A.leadingCoeff).nnNorm (by simpa using hρ)).add continuousAt_const

/-- The local root bound in manuscript Lemma 5.5. `norm_lt_cauchyBound`
covers both |y| ≤ 1 and |y| > 1; continuity then gives one local upper bound. -/
theorem realCurve_roots_eventually_bounded (A : Polynomial (Polynomial ℚ)) (ρ : ℝ)
    (hρ : aeval ρ A.leadingCoeff ≠ 0) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 ρ, ∀ y : ℝ, realCurve A (x, y) = 0 → y < B := by
  have hc : ContinuousAt (fun x : ℝ => aeval x A.leadingCoeff) ρ :=
    ((analyticAt_id (𝕜 := ℝ)).aeval_polynomial A.leadingCoeff).continuousAt
  have hb := (realRootBound_continuousAt A ρ hρ).eventually_lt continuousAt_const
    (show realRootBound A ρ < realRootBound A ρ + 1 by simp)
  refine ⟨(realRootBound A ρ : ℝ) + 1, ?_⟩
  filter_upwards [hc.eventually_ne hρ, hb] with x hx hxB
  intro y hy
  have hl := leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom hx
  have hn := natDegree_map_of_leadingCoeff_ne_zero (aeval x).toRingHom hx
  have hp : realSpecialize A x ≠ 0 := by
    intro hp
    apply hx
    have hh : (realSpecialize A x).leadingCoeff = 0 := by rw [hp, leadingCoeff_zero]
    change (A.map (aeval x).toRingHom).leadingCoeff = 0 at hh
    rw [hl] at hh
    exact hh
  have he : (realSpecialize A x).cauchyBound = realRootBound A x := by
    unfold cauchyBound realRootBound realSpecialize
    rw [hl, hn]
    simp only [coeff_map]
    rfl
  have hyB := (show (realSpecialize A x).IsRoot y from hy).norm_lt_cauchyBound hp
  rw [he] at hyB
  have hh : |y| < (realRootBound A ρ : ℝ) + 1 := by
    exact_mod_cast hyB.trans hxB
  exact (le_abs_self y).trans_lt hh

end KroneckerAlgebraic
