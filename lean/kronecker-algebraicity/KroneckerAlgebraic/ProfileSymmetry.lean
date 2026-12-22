import KroneckerAlgebraic.ProfileBridge
/-! Symmetries of the continuity profile and its normalization in §§6–7. -/
set_option autoImplicit false

noncomputable section
namespace KroneckerAlgebraic
open Filter KroneckerManuscriptCorollaries KroneckerManuscriptTarget
open KroneckerEndpointRoots KroneckerReadableMain KroneckerScopedCanonicalPublishedEuler
open scoped Topology

theorem profile_eq_of_joint (m : ℕ) (hm : 3 ≤ m) (r L : ℝ) (hr : r ∈ interval m)
    (h : KroneckerLogic.JointLimit (height (M := family geometry) (m := m))
      slope value r L) : profile m hm r = L := by
  obtain ⟨x, hx, hs⟩ := dimension_sequence m hm r hr
  exact tendsto_nhds_unique
    (KroneckerLogic.jointLimit_sequence _ _ _ (profile_joint m hm r hr) x hx hs)
    (KroneckerLogic.jointLimit_sequence _ _ _ h x hx hs)

theorem profile_step (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    profile m hm ((m : ℝ) - r)⁻¹ = profile m hm r / ((m : ℝ) - r) := by
  have hr' := KroneckerCanonicalReflectionSlopeGeometry.interior m hm r hr
  apply profile_eq_of_joint m hm _ _ ⟨hr'.1.le, hr'.2.le⟩
  exact KroneckerCanonicalReflectionJointLimit.reflect (finiteHomology geometry) m hm r _ hr
    (profile_joint m hm r ⟨hr.1.le, hr.2.le⟩)

theorem profile_inv (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    profile m hm r⁻¹ = profile m hm r / r := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hp : 0 < r := (lowerRoot_positive hmR).trans hr.1
  have hr' := KroneckerSlopeSymmetry.exchange_mem_interior hmR hr
  simp only [KroneckerSlopeSymmetry.exchange, one_div] at hr'
  apply profile_eq_of_joint m hm _ _ ⟨hr'.1.le, hr'.2.le⟩
  exact KroneckerExchangeJointLimit.joint_exchange (finiteHomology geometry) hp
    (profile_joint m hm r ⟨hr.1.le, hr.2.le⟩)

theorem discriminant_pos {m r : ℝ} (hm : 2 < m)
    (hr : r ∈ Set.Ioo (lowerRoot m) (upperRoot m)) : 0 < discriminant m r := by
  have h := quadratic_factorization (m := m) (r := r) hm.le
  unfold discriminant
  nlinarith [mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hr.1)]

theorem discriminant_inv (m r : ℝ) (hr : r ≠ 0) :
    discriminant m r⁻¹ = discriminant m r / r ^ 2 := by
  dsimp [discriminant]
  field_simp
  ring

theorem discriminant_reflect (m r : ℝ) :
    discriminant m (m - r) = discriminant m r := by
  dsimp [discriminant]
  ring

/-- Invariance of the normalized slope function under inversion. -/
theorem normalized_inv (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    normalized m (profile m hm) r⁻¹ = normalized m (profile m hm) r := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hp : 0 < r := (lowerRoot_positive hmR).trans hr.1
  have hd := discriminant_pos hmR hr
  dsimp [normalized]
  rw [profile_inv m hm r hr, discriminant_inv _ _ hp.ne',
    Real.sqrt_div hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hp]
  field_simp

theorem normalized_step (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    normalized m (profile m hm) ((m : ℝ) - r)⁻¹ = normalized m (profile m hm) r := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hp := KroneckerRealReflectionDynamics.denominator hmR hr
  have hd := discriminant_pos hmR hr
  dsimp [normalized]
  rw [profile_step m hm r hr, discriminant_inv _ _ hp.ne', discriminant_reflect,
    Real.sqrt_div hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hp]
  field_simp

/-- Invariance of the normalized slope function under reflection. -/
theorem normalized_reflect (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    normalized m (profile m hm) ((m : ℝ) - r) = normalized m (profile m hm) r := by
  have hr' := KroneckerCanonicalReflectionSlopeGeometry.interior m hm r hr
  have h := normalized_inv m hm _ hr'
  rw [inv_inv] at h
  exact h.trans (normalized_step m hm r hr)

/-- Invariance under the iterates in Definition 6.9. -/
theorem normalized_orbit (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) (n : ℕ) :
    normalized m (profile m hm) (KroneckerRealReflectionIterates.orbit m r n) =
      normalized m (profile m hm) r := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (normalized_step m hm _
      (KroneckerRealReflectionIterates.interior hmR hr n)).trans ih

end KroneckerAlgebraic
