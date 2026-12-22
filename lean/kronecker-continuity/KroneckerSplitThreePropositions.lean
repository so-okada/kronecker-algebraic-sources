import KroneckerSplitContinuityLemmas

/-! Proposition 9.23. Positive joint limits for three arrows and continuity of the profile. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerSplitThreePropositions
open KroneckerLogic KroneckerManuscriptTarget KroneckerScopedCanonicalPublishedEuler
open KroneckerReadableMain KroneckerManuscriptCorollaries

/-- Proposition 9.23, Claim 1. The proof gives a positive joint limit for every real 1 < r < 2. -/
theorem irrational_limit (r : ℝ) (hr : r ∈ Set.Ioo 1 2) :
    ∃ L : ℝ, 0 < L ∧ JointLimit (height (M:=family geometry) (m:=3)) slope value r L :=
  KroneckerScopedActualFrameJointTransfer.three_positive geometry counting r hr

def threeProfile : ℝ → ℝ := profile 3 (by decide)

/-- Proposition 9.23 (`prop:three-irrational`, p. 196), Claim 2, positivity on the closed interval. -/
theorem threeProfile_positive (r : ℝ) (hr : r ∈ Set.Icc 1 (3/2 : ℝ)) :
    0 < threeProfile r := by
  apply profile_positive
  exact ⟨(KroneckerEndpointRoots.lowerRoot_lt_one (by norm_num : (2 : ℝ) < 3)).trans_le hr.1,
    hr.2.trans_lt (KroneckerEndpointRoots.upperRoot_gt_half (by norm_num : (2 : ℝ) < 3))⟩

/-- Proposition 9.23, Claim 2, the joint limit with the same profile. -/
theorem threeProfile_joint (r : ℝ) (hr : r ∈ Set.Icc 1 (3/2 : ℝ)) :
    JointLimit (height (M:=family geometry) (m:=3)) slope value r (threeProfile r) := by
  apply profile_joint
  exact ⟨(KroneckerEndpointRoots.lowerRoot_lt_one (by norm_num : (2 : ℝ)<3)).le.trans hr.1,
    hr.2.trans (KroneckerEndpointRoots.upperRoot_gt_half (by norm_num : (2 : ℝ)<3)).le⟩

theorem threeProfile_continuous : ContinuousOn threeProfile (Set.Icc 1 (3/2 : ℝ)) := by
  apply KroneckerSplitContinuityLemmas.continuous 3 (Set.Icc 1 (3/2 : ℝ)) threeProfile
  · intro r hr
    exact (KroneckerSplitContinuityLemmas.sequential_iff_joint 3 r _).mpr
      (threeProfile_joint r hr)
  · intro r hr
    apply slope_approximable 3 (by decide) r
    exact ⟨(KroneckerEndpointRoots.lowerRoot_lt_one (by norm_num : (2 : ℝ)<3)).le.trans hr.1,
      hr.2.trans (KroneckerEndpointRoots.upperRoot_gt_half (by norm_num : (2 : ℝ)<3)).le⟩

end KroneckerSplitThreePropositions

#print axioms KroneckerSplitThreePropositions.irrational_limit
#print axioms KroneckerSplitThreePropositions.threeProfile_positive
#print axioms KroneckerSplitThreePropositions.threeProfile_joint
#print axioms KroneckerSplitThreePropositions.threeProfile_continuous
