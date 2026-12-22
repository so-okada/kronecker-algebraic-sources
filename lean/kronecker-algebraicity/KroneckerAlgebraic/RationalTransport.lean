import KroneckerAlgebraic.RationalProfile
import KroneckerReductionWordHelpers
/-! Transport of algebraicity to interior rational slopes by continuity reduction words (§6, Theorem 1.1). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerManuscriptCorollaries KroneckerManuscriptTarget KroneckerEndpointRoots
open KroneckerReductionWordHelpers

theorem profile_reflect (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    profile m hm ((m : ℝ) - r) = profile m hm r := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hr' := KroneckerSlopeSymmetry.reflect_mem_interior hmR hr
  have h := (profile_inv m hm _ hr').symm.trans (profile_step m hm r hr)
  exact (div_left_inj₀ (KroneckerRealReflectionDynamics.denominator hmR hr).ne').mp h

def rationalStep (m : ℕ) : Step → ℚ → ℚ
  | .swap, r => r⁻¹
  | .central, r => m - r

def rationalWord (m : ℕ) : List Step → ℚ → ℚ
  | [], r => r
  | s :: w, r => rationalWord m w (rationalStep m s r)

@[simp] theorem rationalStep_cast (m : ℕ) (s : Step) (r : ℚ) :
    (rationalStep m s r : ℝ) = stepSlope m s r := by
  cases s <;> simp [rationalStep, stepSlope]

@[simp] theorem rationalWord_cast (m : ℕ) (w : List Step) (r : ℚ) :
    (rationalWord m w r : ℝ) = wordSlope m w r := by
  induction w generalizing r with
  | nil => rfl
  | cons s w ih => simp only [rationalWord, wordSlope, ih, rationalStep_cast]

theorem stepSlope_interior (m : ℕ) (hm : 3 ≤ m) (s : Step) (r : ℝ)
    (hr : r ∈ interior m) : stepSlope m s r ∈ interior m := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  cases s with
  | swap =>
    simpa only [stepSlope, KroneckerSlopeSymmetry.exchange, one_div, KroneckerManuscriptTarget.interior] using
      KroneckerSlopeSymmetry.exchange_mem_interior hmR hr
  | central => exact KroneckerSlopeSymmetry.reflect_mem_interior hmR hr

theorem exp_profile_step_algebraic_iff (m : ℕ) (hm : 3 ≤ m) (s : Step) (r : ℚ)
    (hr : (r : ℝ) ∈ interior m) :
    IsAlgebraic ℚ (Real.exp (profile m hm (rationalStep m s r))) ↔
      IsAlgebraic ℚ (Real.exp (profile m hm r)) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hp : 0 < (r : ℝ) := (lowerRoot_positive hmR).trans hr.1
  cases s with
  | central => simp only [rationalStep_cast, stepSlope, profile_reflect m hm r hr]
  | swap =>
    simp only [rationalStep_cast, stepSlope, profile_inv m hm r hr]
    constructor
    · intro h
      have ha := exp_algebraic_rat_mul h r hp.le
      convert ha using 1
      congr 1
      field_simp
    · intro h
      have ha := exp_algebraic_rat_mul h r⁻¹ (by simpa using (inv_nonneg.mpr hp.le))
      simpa only [Rat.cast_inv, div_eq_mul_inv, mul_comm] using ha

theorem exp_profile_word_algebraic_iff (m : ℕ) (hm : 3 ≤ m) (w : List Step) (r : ℚ)
    (hr : (r : ℝ) ∈ interior m) :
    IsAlgebraic ℚ (Real.exp (profile m hm (rationalWord m w r))) ↔
      IsAlgebraic ℚ (Real.exp (profile m hm r)) := by
  induction w generalizing r with
  | nil => rfl
  | cons s w ih =>
    exact (ih (rationalStep m s r)
      (by rw [rationalStep_cast]; exact stepSlope_interior m hm s r hr)).trans
      (exp_profile_step_algebraic_iff m hm s r hr)

/-- Theorem 1.1 for rational slopes in the open root interval. -/
theorem exp_profile_algebraic_rational (m : ℕ) (hm : 3 ≤ m) (r : ℚ)
    (hr : (r : ℝ) ∈ interior m) :
    IsAlgebraic ℚ (Real.exp (profile m hm r)) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  let w := specified m r
  have hf : (rationalWord m w r : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2) := by
    rw [rationalWord_cast, ← slope_eq_wordSlope m hmR w r hr]
    exact specified_fundamental m r hmR hr
  exact (exp_profile_word_algebraic_iff m hm w r hr).mp
    (exp_profile_algebraic_fundamental m hm (rationalWord m w r) hf)

end KroneckerAlgebraic
