import KroneckerAlgebraic.Manuscript
import KroneckerReductionWordHelpers
import KroneckerManuscriptEnvelope
/-! The continuity reduction word, its scale and the principal slope
(Definitions 6.11–6.12 and Lemmas 6.14–6.16).
For m ≥ 3 and a fixed interior slope r, the word `specified m r`
represents the reduction matrix.
Keeping that word fixed, `scale m (specified m r) t` and
`slope m (specified m r) t` represent `ScaleMap(m,r;t)` and
`SlopeImage(m,r;t)` in Definition 6.12(5)–(6), on the stated domain of
nonzero scale. Their values at t = r are the scale and principal slope. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerManuscriptCorollaries KroneckerManuscriptTarget KroneckerEndpointRoots
open KroneckerReductionWordHelpers
open Matrix

/-- Definition 6.12(4). The word `specified m r` uses the exchange, iteration
and reflection choices of Definition 6.11(1), (3) and (5). The scale is
the first coordinate of the matrix in Definition 6.12(3) applied to (1,r),
equivalently `ScaleMap(m,r;r)` from Definition 6.12(5). -/
def principalScale (m : ℕ) (r : ℝ) : ℝ := scale m (specified m r) r

/-- Lemma 6.14, Claim 3. Matrix indices 0 and 1 represent the manuscript
indices 1 and 2. `wordMat_cast` identifies this real matrix with the cast of
the integer reduction matrix. These identities unfold the matrix definitions.
On the interior, `KroneckerReductionWordHelpers.specified_slope` identifies
the quotient with the iterated and reflected principal slope. -/
theorem principal_formulas (m : ℕ) (r : ℝ) :
    let M := wordMat (m : ℝ) (specified m r)
    principalScale m r = M 0 0 + M 0 1 * r ∧
      reducedSlope m r = (M 1 0 + M 1 1 * r) / principalScale m r :=
  ⟨rfl, rfl⟩

/-- Lemma 6.14, Claims 1 and 2. Claim 1 uses positivity directly. -/
theorem principal_range (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    0 < principalScale m r ∧ reducedSlope m r ∈ Set.Icc 1 ((m : ℝ) / 2) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  exact ⟨(scale_slope m hmR (specified m r) r hr).1, reducedSlope_mem m hm r hr⟩

/-- Lemma 6.15, Claims 1 and 2. The scale and principal slope have rational representatives. -/
theorem principal_rational (m : ℕ) (hm : 3 ≤ m) (r : ℚ)
    (hr : (r : ℝ) ∈ interior m) :
    ∃ c s : ℚ, 0 < c ∧ (c : ℝ) = principalScale m r ∧ (s : ℝ) = reducedSlope m r := by
  let w := specified m (r : ℝ)
  let M := wordMat (m : ℤ) w
  let c : ℚ := (M 0 0 : ℚ) + (M 0 1 : ℚ) * r
  have hcast : (M.map (Int.castRingHom ℝ)) = wordMat (m : ℝ) w := by
    simpa [M] using wordMat_cast (m : ℤ) w
  have hc : (c : ℝ) = principalScale m r := by
    change (((M 0 0 : ℚ) + (M 0 1 : ℚ) * r : ℚ) : ℝ) = _
    simp only [Rat.cast_add, Rat.cast_intCast, Rat.cast_mul]
    change _ = wordMat (m : ℝ) w 0 0 + wordMat (m : ℝ) w 0 1 * (r : ℝ)
    rw [← hcast]
    rfl
  have hcpos : 0 < c := by
    have : 0 < (c : ℝ) := by
      rw [hc]
      exact (principal_range m hm r hr).1
    exact_mod_cast this
  refine ⟨c, ((M 1 0 : ℚ) + (M 1 1 : ℚ) * r) / c, hcpos, hc, ?_⟩
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_mul, hc]
  change _ = (wordMat (m : ℝ) w 1 0 + wordMat (m : ℝ) w 1 1 * (r : ℝ)) / _
  rw [← hcast]
  rfl

/-- Lemma 6.16, Claim 2. Use continuity Lemma 10.4, Claim 1(b), at the specified word. -/
theorem principal_discriminant (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ interior m) :
    discriminant m r = principalScale m r ^ 2 * discriminant m (reducedSlope m r) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  exact (KroneckerManuscriptCorollaries.scale_quadratic m hmR (specified m r) r hr).symm

/-- Lemma 6.16, Claim 3. -/
theorem principal_normalized (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ interior m) :
    Manuscript.NormSlope m hm r = Manuscript.NormSlope m hm (reducedSlope m r) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have h := KroneckerManuscriptCorollaries.normalized_word m hm (specified m r) r hr
  rw [← slope_eq_wordSlope m hmR (specified m r) r hr] at h
  exact h

/-- Lemma 6.16, Claim 1, by continuity Proposition 10.10, Claim 2(b). -/
theorem principal_profile (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ interior m) :
    Manuscript.Fm m hm r = principalScale m r * Manuscript.Fm m hm (reducedSlope m r) :=
  KroneckerManuscriptCorollaries.profile_principal m hm r hr

end KroneckerAlgebraic
