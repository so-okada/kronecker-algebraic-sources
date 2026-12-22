import KroneckerManuscriptEnvelope

/-!
# The explicit upper bound for m = 4 and r = 1/2

Example 10.13 (`ex:upper-bound-four-half`, p. 213).
The final inequality specializes the existing manuscript profile theorem;
the roots, specified reduction word, scale, and logarithms are also checked.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerExampleEntropyBound
open KroneckerEndpointRoots KroneckerManuscriptTarget
open KroneckerManuscriptCorollaries KroneckerEntropyProfile
open KroneckerReductionWordHelpers KroneckerReadableMain

theorem roots : lowerRoot 4 = 2-Real.sqrt 3 ∧ upperRoot 4 = 2+Real.sqrt 3 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h12 := Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num)
  have hn3 := Real.sqrt_nonneg (3 : ℝ)
  have hn12 := Real.sqrt_nonneg (12 : ℝ)
  have hs : Real.sqrt 12 = 2*Real.sqrt 3 := by nlinarith
  norm_num [lowerRoot,upperRoot,discriminant,hs]
  constructor <;> ring

theorem half_interior : (1/2 : ℝ) ∈ interior 4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  change lowerRoot 4 < (1/2 : ℝ) ∧ (1/2 : ℝ) < upperRoot 4
  rw [roots.1,roots.2]
  constructor <;> nlinarith

theorem two_interior : (2 : ℝ) ∈ interior 4 := by
  change lowerRoot 4 < (2 : ℝ) ∧ (2 : ℝ) < upperRoot 4
  rw [roots.1,roots.2]
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> linarith

theorem specified_word : specified 4 (1/2) = [.swap] := by
  have hz := KroneckerReductionIndexHelpers.stopping_zero 4 2
    (by norm_num) two_interior (by norm_num)
  norm_num [specified,KroneckerRealFundamentalRepresentative.orient,hz,
    KroneckerRealReflectionIterates.orbit,turns]

theorem principal_slope : reducedSlope 4 (1/2) = 2 := by
  norm_num [reducedSlope,specified_word,KroneckerReductionWordHelpers.slope,
    scale,wordMat,stepMat]

theorem scale_value : scale 4 (specified 4 (1/2)) (1/2) = 1/2 := by
  norm_num [specified_word,scale,wordMat,stepMat]

theorem entropy_expansion :
    entropyUpper 4 2 = 4*Real.log (2)+8*Real.log (8)-7*Real.log (7) := by
  norm_num [entropyUpper,Real.binEntropy]
  rw [Real.log_div (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0)]
  ring

theorem entropy_value : entropyUpper 4 2 = 7*Real.log (16/7) := by
  have h8 : Real.log (8 : ℝ) = 3*Real.log (2) := by
    convert Real.log_pow (2 : ℝ) 3 using 1
    norm_num
  have h16 : Real.log (16 : ℝ) = 4*Real.log (2) := by
    convert Real.log_pow (2 : ℝ) 4 using 1
    norm_num
  rw [entropy_expansion,Real.log_div (by norm_num : (16 : ℝ) ≠ 0)
    (by norm_num : (7 : ℝ) ≠ 0),h8,h16]
  ring

theorem quadratics :
    (4 : ℝ)*(1/2)-1-(1/2)^2 = 3/4 ∧ (4 : ℝ)*2-1-2^2 = 3 := by
  norm_num

theorem normalized_bound_value :
    entropyUpper 4 2 / Real.sqrt 3 * Real.sqrt (3/4) = (7/2)*Real.log (16/7) := by
  have hs : Real.sqrt (3/4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [entropy_value,hs]
  have hn : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp

/-- Example 10.13. The upper bound for the profile at m = 4 and r = 1/2. -/
theorem profile_upper_bound :
    profile 4 (by norm_num) (1/2) ≤ (7/2)*Real.log (16/7) := by
  have h := profile_entropy_envelope 4 (by norm_num) (1/2) half_interior
  rw [principal_slope] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [← quadratic_factorization (by norm_num : (2 : ℝ) ≤ 4)] at h
  norm_num at h
  have he := normalized_bound_value
  norm_num at he
  exact h.trans_eq he

/-- The two entropy arguments and the two contributions in the displayed calculation. -/
theorem entropy_terms :
    entropyUpper 4 2 = 4*Real.binEntropy (1/2) + 8*Real.binEntropy (1/8) ∧
    Real.binEntropy (1/2) = Real.log (2) ∧
    8*Real.binEntropy (1/8) = 8*Real.log (8) - 7*Real.log (7) := by
  have h : entropyUpper 4 2 = 4*Real.binEntropy (1/2) + 8*Real.binEntropy (1/8) := by
    norm_num [entropyUpper]
  have half : Real.binEntropy (1/2) = Real.log (2) := by
    norm_num [Real.binEntropy]
    ring
  refine ⟨h,half,?_⟩
  have he := entropy_expansion
  rw [h,half] at he
  linarith

/-- The equality and inequality preceding the final evaluation of the bound. -/
theorem scaled_profile_chain :
    profile 4 (by norm_num) (1/2) = scale 4 (specified 4 (1/2)) (1/2) *
      profile 4 (by norm_num) 2 ∧
    scale 4 (specified 4 (1/2)) (1/2) * profile 4 (by norm_num) 2 ≤
      scale 4 (specified 4 (1/2)) (1/2) * entropyUpper 4 2 ∧
    scale 4 (specified 4 (1/2)) (1/2) * entropyUpper 4 2 =
      (7/2)*Real.log (16/7) := by
  constructor
  · have h := profile_principal 4 (by norm_num) (1/2) half_interior
    rw [principal_slope] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h
  rw [scale_value]
  constructor
  · exact mul_le_mul_of_nonneg_left (profile_entropy_fundamental 4 (by norm_num) 2
      (by norm_num [Set.mem_Icc])) (by norm_num)
  · rw [entropy_value]
    ring

end KroneckerExampleEntropyBound
