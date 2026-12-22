import KroneckerAlgebraic.ProfileSymmetry
import KroneckerAlgebraic.EndpointTopology
import KroneckerAlgebraic.CenteredSlopes
/-! The range of the normalized slope function and its two endpoint limit sets. -/
set_option autoImplicit false

noncomputable section
namespace KroneckerAlgebraic
open Filter KroneckerManuscriptCorollaries KroneckerManuscriptTarget
open KroneckerEndpointRoots KroneckerRealReflectionIterates
open scoped Topology

/-- Lemma 6.13. The central interval lies inside the open root interval. -/
theorem fundamental_subset_interior (m : ℕ) (hm : 3 ≤ m) :
    Set.Icc 1 ((m : ℝ) / 2) ⊆ interior m := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  intro r hr
  exact ⟨(lowerRoot_lt_one hmR).trans_le hr.1, hr.2.trans_lt (upperRoot_gt_half hmR)⟩

theorem normalized_continuous (m : ℕ) (hm : 3 ≤ m) :
    ContinuousOn (normalized m (profile m hm)) (interior m) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  apply ((profile_continuous m hm).mono
    (show interior m ⊆ interval m from fun _ h => ⟨h.1.le, h.2.le⟩)).div
  · exact (by unfold discriminant; fun_prop :
      Continuous (fun r : ℝ => Real.sqrt (discriminant m r))).continuousOn
  · intro r hr
    exact (Real.sqrt_pos.mpr (discriminant_pos hmR hr)).ne'

theorem normalized_positive (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interior m) :
    0 < normalized m (profile m hm) r := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  exact div_pos (profile_positive m hm r hr) (Real.sqrt_pos.mpr (discriminant_pos hmR hr))

theorem normalized_fundamental_representative (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ interior m) : ∃ s ∈ Set.Icc 1 ((m : ℝ) / 2),
      normalized m (profile m hm) s = normalized m (profile m hm) r := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  let r' := KroneckerRealFundamentalRepresentative.orient r
  have hr' : r' ∈ interior m := KroneckerRealFundamentalRepresentative.orient_interior hmR hr
  have ho : normalized m (profile m hm) r' = normalized m (profile m hm) r := by
    dsimp [r', KroneckerRealFundamentalRepresentative.orient]
    split_ifs
    · rfl
    · exact normalized_inv m hm r hr
  let n := KroneckerRealReflectionFiniteHit.firstHit hmR hr'
  have horb := interior hmR hr' n
  let s := KroneckerCentralStripFold.fold m (orbit m r' n)
  refine ⟨s, KroneckerRealFundamentalRepresentative.fundamental hmR hr, ?_⟩
  have hfold : normalized m (profile m hm) s = normalized m (profile m hm) (orbit m r' n) := by
    dsimp [s, KroneckerCentralStripFold.fold]
    split_ifs
    · rfl
    · exact normalized_reflect m hm _ horb
  exact hfold.trans ((normalized_orbit m hm r' hr' n).trans ho)

/-- The range equals the image of the central interval. -/
theorem normalized_range (m : ℕ) (hm : 3 ≤ m) :
    normalized m (profile m hm) '' interior m =
      normalized m (profile m hm) '' Set.Icc 1 ((m : ℝ) / 2) := by
  apply Set.Subset.antisymm
  · rintro y ⟨r, hr, rfl⟩
    obtain ⟨s, hs, he⟩ := normalized_fundamental_representative m hm r hr
    exact ⟨s, hs, he⟩
  · exact Set.image_mono (fundamental_subset_interior m hm)

/-- Compactness of the normalized range. -/
theorem normalized_range_compact (m : ℕ) (hm : 3 ≤ m) :
    IsCompact (normalized m (profile m hm) '' interior m) := by
  rw [normalized_range]
  exact isCompact_Icc.image_of_continuousOn
    ((normalized_continuous m hm).mono (fundamental_subset_interior m hm))

/-- Limit values at the lower endpoint. -/
theorem lower_cluster (m : ℕ) (hm : 3 ≤ m) :
    endpointCluster (normalized m (profile m hm)) (interior m) (lowerRoot m) =
      normalized m (profile m hm) '' Set.Icc 1 ((m : ℝ) / 2) := by
  rw [← normalized_range]
  apply cluster_eq_range (normalized_range_compact m hm).isClosed
  intro r hr
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  exact ⟨orbit m r, interior hmR hr, KroneckerRealReflectionConvergence.tendsto hmR hr,
    normalized_orbit m hm r hr⟩

/-- Limit values at the upper endpoint. -/
theorem upper_cluster (m : ℕ) (hm : 3 ≤ m) :
    endpointCluster (normalized m (profile m hm)) (interior m) (upperRoot m) =
      normalized m (profile m hm) '' Set.Icc 1 ((m : ℝ) / 2) := by
  rw [← normalized_range]
  apply cluster_eq_range (normalized_range_compact m hm).isClosed
  intro r hr
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  refine ⟨fun n => (m : ℝ) - orbit m r n, ?_, ?_, ?_⟩
  · intro n
    exact KroneckerSlopeSymmetry.reflect_mem_interior hmR (interior hmR hr n)
  · have h := (tendsto_const_nhds (x := (m : ℝ))).sub
      (KroneckerRealReflectionConvergence.tendsto hmR hr)
    have he : (m : ℝ) - lowerRoot m = upperRoot m := by linarith [root_sum (m : ℝ)]
    simpa [he] using h
  · intro n
    exact (normalized_reflect m hm _ (interior hmR hr n)).trans (normalized_orbit m hm r hr n)

/-- Gelfond–Schneider and algebraicity
at slope 3/2 suffice to exclude limits at both endpoints. -/
theorem no_endpoint_limits (m : ℕ) (hm : 3 ≤ m) (gs : GelfondSchneider)
    (ha : IsAlgebraic ℚ (Real.exp (profile m hm (3 / 2)))) :
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (lowerRoot m)) (𝓝 l)) ∧
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (upperRoot m)) (𝓝 l)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2) := ⟨le_rfl, by linarith⟩
  have h32 : (3 / 2 : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2) := ⟨by norm_num, by linarith⟩
  have hn := profile_separation m hm gs ha
  constructor
  · apply no_limit_of_two_cluster_values (v := normalized m (profile m hm) 1)
      (w := normalized m (profile m hm) (3 / 2)) _ _ hn
    · rw [lower_cluster]; exact ⟨1, h1, rfl⟩
    · rw [lower_cluster]; exact ⟨3 / 2, h32, rfl⟩
  · apply no_limit_of_two_cluster_values (v := normalized m (profile m hm) 1)
      (w := normalized m (profile m hm) (3 / 2)) _ _ hn
    · rw [upper_cluster]; exact ⟨1, h1, rfl⟩
    · rw [upper_cluster]; exact ⟨3 / 2, h32, rfl⟩

/-- The two endpoint limit sets equal a compact interval [a,b] with 0 < a < b.
The proof uses continuity, algebraicity at 3/2 and the Gelfond–Schneider theorem. -/
theorem endpoint_description (m : ℕ) (hm : 3 ≤ m) (gs : GelfondSchneider)
    (ha : IsAlgebraic ℚ (Real.exp (profile m hm (3 / 2)))) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      normalized m (profile m hm) '' Set.Icc 1 ((m : ℝ) / 2) = Set.Icc a b ∧
      endpointCluster (normalized m (profile m hm)) (interior m) (lowerRoot m) = Set.Icc a b ∧
      endpointCluster (normalized m (profile m hm)) (interior m) (upperRoot m) = Set.Icc a b ∧
      (∀ r ∈ interior m, a * Real.sqrt (discriminant m r) ≤ profile m hm r ∧
        profile m hm r ≤ b * Real.sqrt (discriminant m r)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2) := ⟨le_rfl, by linarith⟩
  have h32 : (3 / 2 : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2) := ⟨by norm_num, by linarith⟩
  obtain ⟨a, b, ha0, hab, he⟩ := positive_interval_image (by linarith : (1 : ℝ) ≤ m / 2)
    ((normalized_continuous m hm).mono (fundamental_subset_interior m hm))
    (fun r hr => normalized_positive m hm r (fundamental_subset_interior m hm hr))
    h1 h32 (profile_separation m hm gs ha)
  refine ⟨a, b, ha0, hab, he, (lower_cluster m hm).trans he,
    (upper_cluster m hm).trans he, ?_⟩
  intro r hr
  have hv : normalized m (profile m hm) r ∈ Set.Icc a b := by
    rw [← he, ← normalized_range]
    exact ⟨r, hr, rfl⟩
  have hd : 0 < Real.sqrt (discriminant m r) :=
    Real.sqrt_pos.mpr (discriminant_pos (by linarith) hr)
  exact ⟨(le_div_iff₀ hd).mp hv.1, (div_le_iff₀ hd).mp hv.2⟩

/-- The noninteger pair m/2-1/3 and m/2-1/6 supplies the endpoint contradiction without
using `exp_profile_one_algebraic` or an integer-slope algebraicity theorem. -/
theorem no_endpoint_limits_of_centered_algebraicity (m : ℕ) (hm : 3 ≤ m)
    (gs : GelfondSchneider)
    (hleft : IsAlgebraic ℚ (Real.exp (profile m hm (leftSlope m))))
    (hright : IsAlgebraic ℚ (Real.exp (profile m hm (rightSlope m)))) :
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (lowerRoot m)) (𝓝 l)) ∧
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (upperRoot m)) (𝓝 l)) := by
  obtain ⟨h1, h12, h2⟩ := centered_slopes_bounds m hm
  have hs : leftSlope m ∈ Set.Icc 1 ((m : ℝ) / 2) := ⟨h1.le, (h12.trans h2).le⟩
  have ht : rightSlope m ∈ Set.Icc 1 ((m : ℝ) / 2) := ⟨(h1.trans h12).le, h2.le⟩
  have hn := centered_separation m hm (profile m hm) gs
    (profile_positive m hm _ (fundamental_subset_interior m hm hs)) hleft hright
  constructor
  · apply no_limit_of_two_cluster_values (v := normalized m (profile m hm) (leftSlope m))
      (w := normalized m (profile m hm) (rightSlope m)) _ _ hn
    · rw [lower_cluster]; exact ⟨leftSlope m, hs, rfl⟩
    · rw [lower_cluster]; exact ⟨rightSlope m, ht, rfl⟩
  · apply no_limit_of_two_cluster_values (v := normalized m (profile m hm) (leftSlope m))
      (w := normalized m (profile m hm) (rightSlope m)) _ _ hn
    · rw [upper_cluster]; exact ⟨leftSlope m, hs, rfl⟩
    · rw [upper_cluster]; exact ⟨rightSlope m, ht, rfl⟩

end KroneckerAlgebraic
