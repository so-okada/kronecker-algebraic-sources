import KroneckerReductionWordHelpers

/-! Lemma 10.7 (`lem:approaching-dimension-reduction`, p. 206) with the specified reduction constants retained in the type.
The functions `scale m (specified m r) r` and `slope m (specified m r) r`
are the manuscript Scale(m,r) and PrSlope(m,r). -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KroneckerReductionWordHelpers
open KroneckerEndpointRoots KroneckerApproachingDimensionReduction
open KroneckerScopedCanonicalPublishedEuler KroneckerScopedModuli
open KroneckerInteriorAllowedReflection KroneckerCanonicalKroneckerModuli KroneckerOrdinarySingularEuler
variable (H : ∀ m a b, Admissible (space m a b))

theorem specified_reduces_exact (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ Set.Ioo (lowerRoot m) (upperRoot m))  :
    ∀ p : ℕ → Interior H m, Tendsto (fun n => slp H (p n)) atTop (𝓝 r) →
    ∃ q : ℕ → Interior H m,
      (∀ᶠ n in atTop, slp H (q n) ∈ Set.Icc 1 ((m : ℝ)/2)) ∧
      (∀ n, eu H (q n) = eu H (p n)) ∧
      Tendsto (fun n => hgt H (q n) / hgt H (p n)) atTop
        (𝓝 (scale m (specified m r) r)) ∧
      Tendsto (fun n => slp H (q n)) atTop
        (𝓝 (slope m (specified m r) r)) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  let w := specified m r
  let ρ := slope m w r
  have hρ : ρ ∈ Set.Icc 1 ((m : ℝ)/2) := specified_fundamental m r hmR hr
  intro p hp
  let q : ℕ → Interior H m := fun n => applyWord H m hm w (p n)
  obtain ⟨hh, hs⟩ := word_limits H m hm w r hr p hp
  change Tendsto (fun n => hgt H (q n)/hgt H (p n)) atTop (𝓝 (scale m w r)) at hh
  change Tendsto (fun n => slp H (q n)) atTop (𝓝 ρ) at hs
  have hδ := KroneckerEndpointFoldHelpers.radius_pos m ρ hmR hρ
  have hlate : ∀ᶠ n in atTop,
      |slp H (q n)-ρ| < KroneckerEndpointFoldHelpers.radius m ρ := by
    have h := hs.eventually (Metric.ball_mem_nhds ρ hδ)
    simpa only [Metric.mem_ball, Real.dist_eq] using h
  have hf : ∀ᶠ n in atTop,
      slp H (fold H m hm (q n)) ∈ Set.Icc 1 ((m : ℝ)/2) ∧
      eu H (fold H m hm (q n)) = eu H (q n) ∧
      hgt H (fold H m hm (q n))/hgt H (q n) =
        KroneckerEndpointFoldHelpers.scale ρ (slp H (q n)) ∧
      slp H (fold H m hm (q n)) =
        KroneckerEndpointFoldHelpers.foldedSlope m ρ (slp H (q n)) := by
    filter_upwards [hlate] with n hn
    exact KroneckerEndpointFoldHelpers.actual_fold_neighborhood H m hm ρ hρ (q n) hn
  obtain ⟨hhf, hsf⟩ := KroneckerEndpointFoldHelpers.fold_limits m ρ (fun n => slp H (q n)) hs
  have hhf' : Tendsto (fun n => hgt H (fold H m hm (q n))/hgt H (q n)) atTop (𝓝 1) :=
    (tendsto_congr' (hf.mono (fun _ h => h.2.2.1))).mpr hhf
  have hsf' : Tendsto (fun n => slp H (fold H m hm (q n))) atTop (𝓝 ρ) :=
    (tendsto_congr' (hf.mono (fun _ h => h.2.2.2))).mpr hsf
  refine ⟨fun n => fold H m hm (q n), hf.mono (fun _ h => h.1), ?_, ?_, hsf'⟩
  · intro n
    exact (fold_euler H m hm (q n)).trans (word_euler H m hm w (p n))
  · have hmul := hhf'.mul hh
    simp only [one_mul] at hmul
    convert hmul using 1
    funext n
    field_simp [ne_of_gt (hgt_pos H (q n))]


/-- The reduced dimensions use the original sequence index. -/
theorem approaching_dimension_reduction_exact (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ Set.Ioo (lowerRoot m) (upperRoot m)) :
    ∀ p : ℕ → KroneckerManuscriptTarget.Dimension (family H) m,
      Tendsto (fun n => KroneckerManuscriptTarget.height (p n)) atTop atTop →
      Tendsto (fun n => KroneckerManuscriptTarget.slope (p n)) atTop (𝓝 r) →
    ∃ N : ℕ, 1 ≤ N ∧
    ∃ q : ℕ → KroneckerManuscriptTarget.Dimension (family H) m,
      (∀ n, N ≤ n → KroneckerManuscriptTarget.slope (q n) ∈ Set.Icc 1 ((m : ℝ)/2)) ∧
      (∀ n, N ≤ n →
        KroneckerManuscriptTarget.euler (family H) m (q n).val.1 (q n).val.2 =
        KroneckerManuscriptTarget.euler (family H) m (p n).val.1 (p n).val.2) ∧
      Tendsto (fun n => (KroneckerManuscriptTarget.height (q n) : ℝ) /
        KroneckerManuscriptTarget.height (p n)) atTop (𝓝 (scale m (specified m r) r)) ∧
      Tendsto (fun n => KroneckerManuscriptTarget.slope (q n)) atTop (𝓝 (slope m (specified m r) r)) := by
  have hred := specified_reduces_exact H m hm r hr
  intro p _hp_height hp
  have hi : ∀ᶠ n in atTop,
      KroneckerManuscriptTarget.slope (p n) ∈ Set.Ioo (lowerRoot m) (upperRoot m) :=
    hp.eventually (isOpen_Ioo.mem_nhds hr)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hi
  let p₀ : ℕ → Interior H m := fun k => ⟨p (k+N₀), hN₀ (k+N₀) (by omega)⟩
  have hp₀ : Tendsto (fun k => slp H (p₀ k)) atTop (𝓝 r) :=
    hp.comp (tendsto_add_atTop_nat N₀)
  obtain ⟨q₀, hq₀, he, hh, hs⟩ := hred p₀ hp₀
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hq₀
  let q : ℕ → KroneckerManuscriptTarget.Dimension (family H) m :=
    fun n => if N₀ ≤ n then (q₀ (n-N₀)).val else p n
  have hq (n : ℕ) (hn : N₀ ≤ n) : q n = (q₀ (n-N₀)).val := by
    simp only [q, ite_eq_left hn]
  refine ⟨max 1 (N₀+N₁), le_max_left _ _, q, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hn₀ : N₀ ≤ n := by omega
    rw [hq n hn₀]
    exact hN₁ (n-N₀) (by omega)
  · intro n hn
    have hn₀ : N₀ ≤ n := by omega
    rw [hq n hn₀]
    simpa only [eu, p₀, Nat.sub_add_cancel hn₀] using he (n-N₀)
  · have heq : (fun n => (KroneckerManuscriptTarget.height (q n) : ℝ) /
          KroneckerManuscriptTarget.height (p n)) =ᶠ[atTop]
        (fun n => hgt H (q₀ (n-N₀)) / hgt H (p₀ (n-N₀))) := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      simp only [hq n hn, hgt, p₀, Nat.sub_add_cancel hn]
    exact (tendsto_congr' heq).mpr (hh.comp (tendsto_sub_atTop_nat N₀))
  · have heq : (fun n => KroneckerManuscriptTarget.slope (q n)) =ᶠ[atTop]
        (fun n => slp H (q₀ (n-N₀))) := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      simp only [hq n hn, slp]
    exact (tendsto_congr' heq).mpr (hs.comp (tendsto_sub_atTop_nat N₀))

end KroneckerReductionWordHelpers
