import KroneckerExplicitFiniteBound
import KroneckerManuscriptCorollaries
import KroneckerEntropyProfile
import KroneckerSplitInteriorPropositions
import KroneckerReductionWordHelpers

/-!
# The entropy upper bound at the principal slope

The internal reducedSlope m r is the manuscript principal slope PrSlope(m,r). Transport the
normalized profile along the specified reflection word, then apply the entropy bound on
[1,m/2]. The square-root envelope is a separate estimate.

PDF references:
- Definition 10.1 (`def:reduced-slope-scale`, p. 199)
- Corollary 10.12 (`cor:upper-bound`, p. 211)
-/

set_option autoImplicit false
namespace KroneckerManuscriptCorollaries
noncomputable section
open KroneckerManuscriptTarget KroneckerReadableMain KroneckerScopedCanonicalPublishedEuler
open KroneckerEndpointRoots KroneckerSlopeSymmetry
open KroneckerEntropyProfile KroneckerReductionWordHelpers

/-- The uniform square-root envelope, together with nonnegativity.
The exact entropy bound of Corollary 10.12 (`cor:upper-bound`, p. 211) is `profile_entropy_envelope` below.
Both statements concern the witness constructed in `KroneckerReadableMain.main`. -/
theorem profile_envelope (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interval m) :
    0 ≤ profile m hm r ∧ profile m hm r ≤
      (m : ℝ) * Real.log (2) * Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) - 2)) *
        Real.sqrt ((KroneckerEndpointRoots.upperRoot m - r) *
          (r - KroneckerEndpointRoots.lowerRoot m)) := by
  exact KroneckerLimitEnvelopeWithError.limit_bounds (family geometry) m
    (KroneckerExplicitFiniteBound.error m) (KroneckerExplicitFiniteBound.finite_envelope m hm)
    r (profile m hm r) (slope_approximable m hm r hr) (profile_joint m hm r hr)

private theorem quadratic_pos (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ interior m) : 0 < slopeQuadratic m r := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  rw [← root_gap_product hmR]
  exact mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hr.1)

/-- PrSlope(m,r) from Definition 10.1, realized by the specified reduction
word of Lemma 10.4 (`lem:specified-reduction-word`, p. 202), Claim 2(a). Claim 3 of Lemma 10.3 (`lem:principal-slope-range`, p. 201) gives its range. -/
def reducedSlope (m : ℕ) (r : ℝ) : ℝ :=
  KroneckerReductionWordHelpers.slope m (specified m r) r

theorem reducedSlope_mem (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    reducedSlope m r ∈ Set.Icc 1 ((m : ℝ) / 2) :=
  specified_fundamental m r (by exact_mod_cast (show 2 < m by omega)) hr

theorem reducedSlope_eq_self (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ interior m) (hf : r ∈ Set.Icc 1 ((m : ℝ) / 2)) :
    reducedSlope m r = r := by
  unfold reducedSlope
  rw [specified_identity m r (by exact_mod_cast (show 2 < m by omega)) hr hf]
  simp [KroneckerReductionWordHelpers.slope, scale, wordMat]

private theorem stepSlope_interior (m : ℕ) (hm : 3 ≤ m) (s : Step) (r : ℝ)
    (hr : r ∈ interior m) : stepSlope m s r ∈ interior m := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  cases s with
  | swap =>
    simpa [stepSlope, KroneckerManuscriptTarget.interior, exchange, one_div] using
      exchange_mem_interior hmR hr
  | central => exact reflect_mem_interior hmR hr

private theorem normalized_step (m : ℕ) (hm : 3 ≤ m) (s : Step) (r : ℝ)
    (hr : r ∈ interior m) :
    profile m hm r / Real.sqrt (slopeQuadratic m r) =
      profile m hm (stepSlope m s r) / Real.sqrt (slopeQuadratic m (stepSlope m s r)) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hr0 : 0 < r := (lowerRoot_positive hmR).trans hr.1
  cases s with
  | swap =>
    have hq : slopeQuadratic m r⁻¹ = slopeQuadratic m r / r ^ 2 := by
      simpa [exchange, one_div] using slopeQuadratic_exchange (m := (m : ℝ)) (ne_of_gt hr0)
    have hf := KroneckerSplitInteriorPropositions.interior_exchange m hm r hr
    change profile m hm r = r * profile m hm r⁻¹ at hf
    simp only [stepSlope, hq, Real.sqrt_div (quadratic_pos m hm r hr).le,
      Real.sqrt_sq hr0.le]
    rw [hf]
    field_simp [ne_of_gt hr0, ne_of_gt (Real.sqrt_pos.mpr (quadratic_pos m hm r hr))]
  | central =>
    have hf := KroneckerSplitInteriorPropositions.interior_reflection m hm r hr
    change profile m hm r = profile m hm ((m : ℝ) - r) at hf
    have hq := slopeQuadratic_reflect (m : ℝ) r
    change slopeQuadratic m ((m : ℝ) - r) = slopeQuadratic m r at hq
    simp only [stepSlope, hf, hq]

/-- Iterate the symmetries in Proposition 10.10 (`prop:interior-limit`, p. 209), Claim 2(a)
(`eq:entropy-symmetries`) after normalizing by sqrt(m*r-1-r^2). -/
theorem normalized_word (m : ℕ) (hm : 3 ≤ m) (w : List Step) (r : ℝ)
    (hr : r ∈ interior m) :
    profile m hm r / Real.sqrt (slopeQuadratic m r) =
      profile m hm (wordSlope m w r) / Real.sqrt (slopeQuadratic m (wordSlope m w r)) := by
  induction w generalizing r with
  | nil => rfl
  | cons s w ih =>
    exact (normalized_step m hm s r hr).trans
      (ih _ (stepSlope_interior m hm s r hr))

/-- The homogeneous quadratic form is invariant under both generators. -/
private theorem word_form (m : ℝ) (w : List Step) (v : Fin 2 → ℝ) :
    let y := (wordMat m w).mulVec v
    m * y 0 * y 1 - y 0 ^ 2 - y 1 ^ 2 = m * v 0 * v 1 - v 0 ^ 2 - v 1 ^ 2 := by
  induction w generalizing v with
  | nil => simp [wordMat]
  | cons s w ih =>
    simp only [wordMat, ← Matrix.mulVec_mulVec]
    refine (ih ((stepMat m s).mulVec v)).trans ?_
    cases s <;> simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Claim 1(b) of Lemma 10.4, for every reduction word. -/
theorem scale_quadratic (m : ℝ) (hm : 2 < m) (w : List Step) (t : ℝ)
    (ht : t ∈ Set.Ioo (lowerRoot m) (upperRoot m)) :
    scale m w t ^ 2 * slopeQuadratic m (KroneckerReductionWordHelpers.slope m w t) =
      slopeQuadratic m t := by
  let b := wordMat m w 1 0 + wordMat m w 1 1 * t
  have ha := (scale_slope m hm w t ht).1.ne'
  calc
    _ = m * scale m w t * b - scale m w t ^ 2 - b ^ 2 := by
      change scale m w t ^ 2 * (m * (b / scale m w t) - 1 - (b / scale m w t) ^ 2) = _
      field_simp [ha]
    _ = slopeQuadratic m t := by
      simpa [scale, b, pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, slopeQuadratic]
        using word_form m w (pair 1 t)

/-- Claim 2(b) of Proposition 10.10. Positivity fixes the square root
of the squared scale in the quadratic identity. -/
theorem profile_principal (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    profile m hm r = scale m (specified m r) r * profile m hm (reducedSlope m r) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hs := scale_slope m hmR (specified m r) r hr
  have hq := scale_quadratic m hmR (specified m r) r hr
  have hnorm := normalized_word m hm (specified m r) r hr
  rw [← slope_eq_wordSlope m hmR (specified m r) r hr] at hnorm
  change profile m hm r / Real.sqrt (slopeQuadratic m r) =
    profile m hm (reducedSlope m r) / Real.sqrt (slopeQuadratic m (reducedSlope m r)) at hnorm
  change scale m (specified m r) r ^ 2 * slopeQuadratic m (reducedSlope m r) = slopeQuadratic m r at hq
  have hp := Real.sqrt_pos.mpr (quadratic_pos m hm r hr)
  have ht := Real.sqrt_pos.mpr (quadratic_pos m hm (reducedSlope m r) hs.2)
  have he := (div_eq_div_iff hp.ne' ht.ne').mp hnorm
  rw [← hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.1.le] at he
  apply mul_right_cancel₀ ht.ne'
  exact he.trans (by ring)

/-- Corollary 10.12 (`eq:main-bound`, p. 211) at PrSlope(m,r).
The reduced-interval bound is `eq:entropy-reduced-profile`. The normalized
symmetries then transport it along the specified reduction word. -/
theorem profile_entropy_envelope (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ interior m) :
    profile m hm r ≤
      entropyUpper m (reducedSlope m r) /
        Real.sqrt ((m : ℝ) * reducedSlope m r - 1 - (reducedSlope m r) ^ 2) *
        Real.sqrt ((upperRoot m - r) * (r - lowerRoot m)) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hs := reducedSlope_mem m hm r hr
  have hbound := profile_entropy_fundamental m hm _ hs
  have hnorm := normalized_word m hm (specified m r) r hr
  rw [← slope_eq_wordSlope m hmR (specified m r) r hr] at hnorm
  change profile m hm r / Real.sqrt (slopeQuadratic m r) =
    profile m hm (reducedSlope m r) / Real.sqrt (slopeQuadratic m (reducedSlope m r)) at hnorm
  rw [← quadratic_factorization hmR.le]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (quadratic_pos m hm r hr))).mp
  exact hnorm.trans_le (div_le_div_of_nonneg_right hbound (Real.sqrt_nonneg _))

end
end KroneckerManuscriptCorollaries
