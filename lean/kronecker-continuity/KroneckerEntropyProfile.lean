import KroneckerEntropyFiniteCount
import KroneckerBinomialEntropy
import KroneckerManuscriptCorollaries

/-! Equation (10.11) and the reduced-interval bound (10.12).
The passage to the profile uses the joint limit (1.2) of Theorem 1.1. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace KroneckerEntropyProfile
open KroneckerManuscriptTarget KroneckerScopedCanonicalPublishedEuler
open KroneckerReadableMain KroneckerManuscriptCorollaries KroneckerLogic
open KroneckerEndpointRoots KroneckerScopedActualFrameApplication

/-- Equation (10.11), including its factor m. -/
theorem multiplied_euler_bound (m a b : ℕ) (hm : 3 ≤ m)
    (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    (m : ℤ) * euler (family geometry) m a b ≤
      ((m * (a + 1)).choose b : ℤ) * ((m * b).choose a : ℤ) := by
  obtain ⟨p, hpm, hpa, hpb, _⟩ :=
    KroneckerFrameIdentity.parameters_exist m a b hm ha hab hc
  have h := KroneckerEntropyFiniteCount.connected_frame_card_le p
  have hz : (Nat.card {g : KroneckerColoring.Coloring p.m (KroneckerFrameIdentity.frameLength p) //
      KroneckerStack.Connected p.m
        (KroneckerColoring.word (KroneckerFrameIdentity.frameShape p) g) 0} : ℤ) ≤
      ((p.m * (p.a + 1)).choose p.b : ℤ) * ((p.m * p.b).choose p.a : ℤ) := by
    exact_mod_cast h
  rw [finite_coloring_identity geometry counting p] at hz
  simpa only [hpm, hpa, hpb] using hz

theorem weighted_log_bound (m a b : ℕ) (hm : 3 ≤ m)
    (ha : 2 ≤ a) (hab : a < b) (hbm : b < m * a) (hc : a.Coprime b)
    (hE : 0 < euler (family geometry) m a b)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log (euler (family geometry) m a b : ℝ) ≤
      (m : ℝ) * ((a : ℝ) + 1) * Real.log (1 + x) - (b : ℝ) * Real.log (x) +
        (m : ℝ) * b * Real.log (1 + y) - (a : ℝ) * Real.log (y) := by
  have hb₁ : b ≤ m * (a + 1) := by nlinarith
  have ha₁ : a ≤ m * b := by nlinarith
  have hcount := multiplied_euler_bound m a b hm ha hab hc
  have hcount' : euler (family geometry) m a b ≤
      ((m * (a + 1)).choose b : ℤ) * ((m * b).choose a : ℤ) :=
    (le_mul_of_one_le_left hE.le (by exact_mod_cast (show 1 ≤ m by omega))).trans hcount
  have hp₁ : (0 : ℝ) < (m * (a + 1)).choose b := by
    exact_mod_cast Nat.choose_pos hb₁
  have hp₂ : (0 : ℝ) < (m * b).choose a := by exact_mod_cast Nat.choose_pos ha₁
  have hl := Real.log_le_log (by exact_mod_cast hE)
    (show (euler (family geometry) m a b : ℝ) ≤
      ((m * (a + 1)).choose b : ℝ) * ((m * b).choose a : ℝ) by exact_mod_cast hcount')
  rw [Real.log_mul (ne_of_gt hp₁) (ne_of_gt hp₂)] at hl
  have h₁ := KroneckerBinomialEntropy.log_choose_le (m * (a + 1)) b hb₁ x hx
  have h₂ := KroneckerBinomialEntropy.log_choose_le (m * b) a ha₁ y hy
  push_cast at h₁ h₂
  linarith

/-- Definition 10.11(2). The normalized two-binomial bound in binary entropy notation. -/
def entropyUpper (m : ℕ) (s : ℝ) : ℝ :=
  (m : ℝ) * Real.binEntropy (s / m) +
    (m : ℝ) * s * Real.binEntropy (1 / ((m : ℝ) * s))

theorem entropyUpper_continuousAt (m : ℕ) (hm : 3 ≤ m) (s : ℝ) (hs : 0 < s) :
    ContinuousAt (entropyUpper m) s := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold entropyUpper
  fun_prop (disch := positivity)

theorem fundamental_mem_interval (m : ℕ) (hm : 3 ≤ m) (s : ℝ)
    (hs : s ∈ Set.Icc 1 ((m : ℝ) / 2)) : s ∈ interval m := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  exact ⟨(lowerRoot_lt_one hmR).le.trans hs.1,
    hs.2.trans (upperRoot_gt_half hmR).le⟩

theorem profile_entropy_open (m : ℕ) (hm : 3 ≤ m) (s : ℝ)
    (hs : s ∈ Set.Ioo 1 ((m : ℝ) / 2)) :
    profile m hm s ≤ entropyUpper m s := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hs0 : 0 < s := by linarith [hs.1]
  have hsm : s < (m : ℝ) := by linarith [hs.2]
  have hms : 1 < (m : ℝ) * s := by nlinarith [hs.1]
  let x := s / ((m : ℝ) - s)
  let y := 1 / ((m : ℝ) * s - 1)
  have hx : 0 < x := div_pos hs0 (sub_pos.mpr hsm)
  have hy : 0 < y := div_pos zero_lt_one (sub_pos.mpr hms)
  have hsi := fundamental_mem_interval m hm s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨p, ha, hr⟩ := dimension_sequence m hm s hsi
  have hv := jointLimit_sequence _ _ _ (profile_joint m hm s hsi) p ha hr
  let B : ℕ → ℝ := fun n =>
    (m : ℝ) * (1 + 1 / (height (p n) : ℝ)) * Real.log (1 + x) -
      slope (p n) * Real.log (x) +
      (m : ℝ) * slope (p n) * Real.log (1 + y) - Real.log (y)
  have hbound : ∀ᶠ n in atTop, value (p n) ≤ B n := by
    filter_upwards [ha.eventually (eventually_ge_atTop 2),
      (tendsto_order.mp hr).1 1 hs.1,
      (tendsto_order.mp hr).2 (m : ℝ) hsm] with n han hlo hhi
    have hap : (0 : ℝ) < (p n).val.1 := by
      exact_mod_cast (p n).property.1
    have hab : (p n).val.1 < (p n).val.2 := by
      have h := (lt_div_iff₀ hap).mp hlo
      simp only [one_mul] at h
      exact_mod_cast h
    have hbm : (p n).val.2 < m * (p n).val.1 := by
      have h := (div_lt_iff₀ hap).mp hhi
      exact_mod_cast h
    have h := weighted_log_bound m (p n).val.1 (p n).val.2 hm han hab hbm
      (p n).property.2.2.1 (semantic_properties.2.2 m hm _ _ (p n).property) x y hx hy
    have hd := div_le_div_of_nonneg_right h hap.le
    change _ ≤ B n
    convert hd using 1
    · rfl
    · dsimp only [B, KroneckerManuscriptTarget.slope, KroneckerManuscriptTarget.height]
      field_simp [ne_of_gt hap]
  have hi : Tendsto (fun n => 1 / (height (p n) : ℝ)) atTop (𝓝 0) :=
    KroneckerLowerEntropyKernel.constant_over_height _
      (tendsto_natCast_atTop_atTop.comp ha) 1
  have hB : Tendsto B atTop (𝓝
      ((m : ℝ) * Real.log (1 + x) - s * Real.log (x) +
        (m : ℝ) * s * Real.log (1 + y) - Real.log (y))) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := ((((hc.add hi).const_mul (m : ℝ)).mul_const
      (Real.log (1 + x))).sub (hr.mul_const (Real.log (x)))).add
        ((hr.const_mul (m : ℝ)).mul_const (Real.log (1 + y)))
    simpa only [add_zero, mul_one] using h.sub_const (Real.log (y))
  have h := le_of_tendsto_of_tendsto hv hB hbound
  have h₁ := KroneckerBinomialEntropy.optimized (m : ℝ) s hs0 hsm
  have h₂ := KroneckerBinomialEntropy.optimized ((m : ℝ) * s) 1 zero_lt_one hms
  dsimp [x, y] at h
  simp only [one_mul] at h₂
  unfold entropyUpper
  linarith

/-- Equation (10.12), including both endpoints by continuity from Theorem 1.1. -/
theorem profile_entropy_fundamental (m : ℕ) (hm : 3 ≤ m) (s : ℝ)
    (hs : s ∈ Set.Icc 1 ((m : ℝ) / 2)) :
    profile m hm s ≤ entropyUpper m s := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hclosure : closure (Set.Ioo 1 ((m : ℝ) / 2)) = Set.Icc 1 ((m : ℝ) / 2) :=
    closure_Ioo (by linarith)
  apply le_on_closure (profile_entropy_open m hm)
  · rw [hclosure]
    exact (profile_continuous m hm).mono (fun t ht => fundamental_mem_interval m hm t ht)
  · rw [hclosure]
    intro t ht
    exact (entropyUpper_continuousAt m hm t (by linarith [ht.1])).continuousWithinAt
  · rwa [hclosure]

end KroneckerEntropyProfile
