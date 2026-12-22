import KroneckerManuscriptEnvelope
import KroneckerRootCrossRatioOrbit
import KroneckerSplitFrameResults

/-!
# Canonical frames, exact slope iterates, and current proof details

The all-orders calculation below takes the functional equation as a hypothesis.
The unconditional degree-one result is `blmmr_first_coefficient`.
The rational approximation and finite logarithmic estimates are internal proofs.

PDF references:
- Definition 2.29 (`def:frame`, p. 26)
- Proposition 2.35 (`prop:frame`, p. 35)
- Lemma 10.2 (`lem:endpoint-ratio-steps`, p. 200)
- Lemma 10.3 (`lem:principal-slope-range`, p. 201)
- Lemma 10.4 (`lem:specified-reduction-word`, p. 202)
- Definition 10.9 (`def:run-slope-growth`, p. 209)
- Proposition 10.10 (`prop:interior-limit`, p. 209)
- Definition 10.11 (`def:upper-bound-functions`, p. 211)
- Corollary 10.12 (`cor:upper-bound`, p. 211)
-/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology BigOperators

namespace KroneckerManuscriptFrameDetails
open KroneckerFrameIdentity KroneckerScopedModuli
open KroneckerFiniteEnumerationSourceSplit KroneckerPublishedEnumerationApplication
open KroneckerSourceParameterGates KroneckerSourcePartitionSums
open KroneckerColoring KroneckerWeights

/-- Proposition 2.35, Claim 2 (proof on p. 36). For i ≥ 1 this gives p₁,ᵢ = p₂,ᵢ = choose m i.
The same formula gives the constant term 1 and vanishes for i > m. -/
theorem incoming_specialization (m : ℕ) :
    (incoming m).coeff = fun i => (Nat.choose m i : ℚ) := by
  funext i
  exact incoming_coefficient m i

/-- The dimensions and determinant required by the frame specialization. -/
theorem frame_conditions (p : Parameters) :
    p.a + 1 ≤ p.d₁ ∧ p.b + 1 ≤ p.d₂ ∧
      (p.a : ℤ) * p.d₂ - (p.b : ℤ) * p.d₁ = -1 := by
  have h₁ := p.hd₁
  have h₂ := p.hd₂
  have hd := p.determinant
  exact ⟨by omega, by omega, by linarith⟩

/-- Apply the counting series expansion at k = 1 with the two incoming coefficient
functions to identify the coefficient of t with the weighted sum over tight gradings. -/
theorem weighted_wall_coefficient (B : BLMMRTheorem410) (p : Parameters) :
    (weightedCount (fun d : Grades p.m (ambientLength p) =>
      KroneckerTight.Tight (frameShape p) p.a p.b (representative d)) : ℚ) =
      PowerSeries.coeff 1 (B.wall p.m p.a p.b) := by
  rw [← KroneckerSourceGradingDictionary.weighted_tight_eq,
    ← incoming_partition_enumeration]
  have h := source_hypotheses p
  have hc : ∀ P : Nat.Partition p.a × Nat.Partition p.b,
      B.lambda p.a p.b P =
        KroneckerSourcePartitionSums.coefficient (ambientLength p) p.a p.b (frameShape p) P := by
    intro P
    have he := B.count p.a p.b p.d₁ p.d₂ (frameShape p) h.1 h.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 (ambient_path_maximal p)
      h.2.2.2.2.2.2.2.1 P
    simpa only [ambientLength, frameLength, p.length_eq] using he
  rw [partitionSum]
  simp_rw [← hc]
  let total (a b : ℕ) : ℚ :=
    ∑ P : Nat.Partition a × Nat.Partition b, (B.lambda a b P : ℚ) *
      sigWeight (incoming p.m).coeff (incoming p.m).coeff P
  have he := (B.expansion p.m p.a p.b 1 p.hm h.1 h.2.1 p.coprime (by decide)).symm
  change total (1 * p.a) (1 * p.b) = _ at he
  change total p.a p.b = _
  simpa only [one_mul] using he

/-- Coefficient one of the functional equation is the complete bipartite Euler sum. -/
theorem wall_first_coefficient (B : BLMMRTheorem410) (hB : BLMMRTheorem32 B)
    (p : Parameters) :
    PowerSeries.coeff 1 (B.wall p.m p.a p.b) = (bipartiteSum p.m p.a p.b : ℚ) := by
  have h := (hB p.m p.a p.b p.hm (by have := p.ha; omega)
    (by have := p.ha; have := p.hab; omega) p.coprime).2 1
  simpa [rationalPower_linear, rationalPower_constant] using h

/-- RW's first total is the target dimension, and its second is the source dimension. -/
theorem bipartite_first_euler (G : Geometry) (hRW : RWTheorem121 G) (p : Parameters) :
    bipartiteSum p.m p.a p.b =
      (p.m : ℤ) * G.euler (KroneckerAllMPublishedDatum.datum p.m p.b p.a) := by
  have h := hRW p.m p.a p.b 1 p.hm (by have := p.ha; omega)
    (by have := p.ha; have := p.hab; omega) p.coprime (by decide)
  simpa only [one_mul] using h

/-- The coefficient specialization, first-coefficient identity, and vertex exchange. -/
theorem specialized_weighted_euler (G : Geometry) (B : BLMMRTheorem410)
    (hB : BLMMRTheorem32 B) (hRW : RWTheorem121 G) (p : Parameters) :
    (weightedCount (fun d : Grades p.m (ambientLength p) =>
      KroneckerTight.Tight (frameShape p) p.a p.b (representative d)) : ℚ) =
      (p.m : ℚ) * (G.euler (KroneckerAllMPublishedDatum.datum p.m p.a p.b) : ℚ) := by
  rw [weighted_wall_coefficient B p, wall_first_coefficient B hB p,
    bipartite_first_euler G hRW p, euler_exchange G p.m p.a p.b]
  push_cast
  rfl

/-- The quadratic obstruction in the empty-moduli case of the manuscript proof. -/
theorem empty_case_quadratic (m a b : ℕ) (ha : 2 ≤ a) (hb : m * a ≤ b) :
    1 < (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ) * a * b := by
  have haZ : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hbZ : (m : ℤ) * a ≤ b := by exact_mod_cast hb
  have hp := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (sub_nonneg.mpr hbZ)
  nlinarith

end KroneckerManuscriptFrameDetails

namespace KroneckerManuscriptInteriorDetails
open KroneckerWordCounts KroneckerFrameBadDensity KroneckerEulerObservables

/-- Reduced fractions in the open interval, including arbitrarily large denominators. -/
theorem principal_approximation (U r δ : ℝ) (hU : 1 < U)
    (hr : r ∈ Set.Icc 1 U) (hδ : 0 < δ) (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ 2 ≤ a ∧ a < b ∧ a.Coprime b ∧
      (b : ℝ) / a ∈ Set.Ioo 1 U ∧ dist ((b : ℝ) / a) r < δ := by
  have hgap : max 1 (r - δ / 2) < min U (r + δ / 2) := by
    apply lt_min
    · exact max_lt hU (by linarith [hr.2])
    · exact max_lt (by linarith [hr.1]) (by linarith)
  obtain ⟨s, hslo, hshi⟩ := exists_between hgap
  have hs1 : 1 < s := (le_max_left _ _).trans_lt hslo
  have hsU : s < U := hshi.trans_le (min_le_left _ _)
  have hsr : dist s r < δ / 2 := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 1 (r - δ / 2)).trans_lt hslo],
      by linarith [hshi.trans_le (min_le_right U (r + δ / 2))]⟩
  let ε := min (U - s) (δ / 2)
  have hε : 0 < ε := lt_min (sub_pos.mpr hsU) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  obtain ⟨a, b, hNa, ha, hab, hc, he⟩ :=
    KroneckerPrimitiveApproximation.primitive_approximation s hs1 (max N K)
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hKa : (K : ℝ) ≤ a := by exact_mod_cast (show K ≤ a by omega)
  have hsmall : 2 / (a : ℝ) < ε := by
    apply (div_lt_iff₀ haR).mpr
    have hh := (div_lt_iff₀ hε).mp hK
    nlinarith
  have hd := he.trans_lt hsmall
  have hhi := hd.trans_le (min_le_left (U - s) (δ / 2))
  rw [Real.dist_eq, abs_lt] at hhi
  refine ⟨a, b, by omega, ha, hab, hc, ⟨?_, by linarith [hhi.2]⟩, ?_⟩
  · apply (lt_div_iff₀ haR).mpr
    simpa only [one_mul] using (show (a : ℝ) < b by exact_mod_cast hab)
  · calc
      dist ((b : ℝ) / a) r ≤ dist ((b : ℝ) / a) s + dist s r := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add
        (hd.trans_le (min_le_right (U - s) (δ / 2))) hsr
      _ = δ := by ring

/-- The approximating sequence has positive coprime dimensions and divergent denominators. -/
theorem principal_sequence (U r : ℝ) (hU : 1 < U) (hr : r ∈ Set.Icc 1 U) :
    ∃ a b : ℕ → ℕ,
      (∀ n, 2 ≤ a n ∧ a n < b n ∧ (a n).Coprime (b n) ∧
        (b n : ℝ) / a n ∈ Set.Ioo 1 U) ∧
      Tendsto a atTop atTop ∧
      Tendsto (fun n => (b n : ℝ) / a n) atTop (𝓝 r) := by
  let X := {p : ℕ × ℕ // 2 ≤ p.1 ∧ p.1 < p.2 ∧ p.1.Coprime p.2 ∧
    (p.2 : ℝ) / p.1 ∈ Set.Ioo 1 U}
  have hd : KroneckerLogic.Approximable (fun x : X => x.val.1)
      (fun x => (x.val.2 : ℝ) / x.val.1) r := by
    intro δ hδ N
    obtain ⟨a, b, hN, ha, hab, hc, hs, he⟩ := principal_approximation U r δ hU hr hδ N
    exact ⟨⟨(a, b), ha, hab, hc, hs⟩, hN, he⟩
  obtain ⟨x⟩ := KroneckerLogic.approaching_nonempty _ _ hd
  exact ⟨(fun n => (x.val n).val.1), (fun n => (x.val n).val.2),
    (fun n => (x.val n).property), x.property.1, x.property.2⟩

/-- The explicit quadratic estimate for dimensions whose slope lies in [1,m/2]. -/
theorem principal_quadratic (m a b : ℕ) (hm : 3 ≤ m) (ha : 0 < a)
    (hab : a ≤ b) (hb : 2 * b ≤ m * a) :
    (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ) * a * b ≤ (2 - (m : ℤ)) * (a : ℤ)^2 ∧
      (2 - (m : ℤ)) * (a : ℤ)^2 < 0 := by
  have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have habZ : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hbZ : 2 * (b : ℤ) ≤ (m : ℤ) * a := by exact_mod_cast hb
  have hma : 2 * (a : ℤ) ≤ (m : ℤ) * a := by nlinarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr habZ)
    (show (b : ℤ) - ((m : ℤ) - 1) * a ≤ 0 by nlinarith)
  exact ⟨by nlinarith, mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos haZ)⟩

/-- The finite lower bound displayed in the proof of Proposition 10.10 (`prop:interior-limit`, p. 209).
The natural-number exponent (a+2)/2 is ceil((a+1)/2). -/
theorem finite_euler_log_lower (m : ℕ) (hm : 3 ≤ m) (x : EulerPoint m)
    (hl : ∀ r ∈ frameWord x.P.a x.P.b x.P.d₁, 1 ≤ r ∧ r ≤ m - 1) :
    (((((x.P.a + 2) / 2 : ℕ) : ℝ) - 1) / (x.P.a : ℝ)) * Real.log (m : ℝ) ≤
      KroneckerEulerObservables.value x := by
  have hne : frameWord x.P.a x.P.b x.P.d₁ ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp only [KroneckerFrameWord.frameWord_length, List.length_nil] at h
    omega
  have hc := KroneckerWordBounds.runCount_lower_bound m hm _ hne hl
  rw [KroneckerFrameWord.frameWord_length, point_dictionary m x] at hc
  have hlog := KroneckerLogCountBounds.log_power_lower (by omega : 0 < m) hc
  have hE := KroneckerEulerFramePositivity.euler_positive_of_alphabet m hm x hl
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hER : (0 : ℝ) < x.E := by exact_mod_cast hE
  have haR : (0 : ℝ) < x.P.a := by exact_mod_cast (show 0 < x.P.a by have := x.P.ha; omega)
  rw [Nat.cast_mul, Real.log_mul (ne_of_gt hmR) (ne_of_gt hER)] at hlog
  change _ ≤ Real.log (x.E : ℝ) / (x.P.a : ℝ)
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right haR).mpr
  have hceil : (x.P.a + 1 + 1) / 2 = (x.P.a + 2) / 2 := by omega
  rw [hceil] at hlog
  nlinarith

/-- The finite coefficient tends to one half as the denominator tends to infinity. -/
theorem half_density_limit (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => (((((a n + 2) / 2 : ℕ) : ℝ) - 1) / (a n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi : Tendsto (fun n => 1 / (a n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    KroneckerLowerEntropyKernel.constant_over_height _ (tendsto_natCast_atTop_atTop.comp ha) 1
  have hlo : Tendsto (fun n => (1 / 2 : ℝ) - 1 / (a n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hi :
      Tendsto (fun n => (1 / 2 : ℝ) - 1 / (a n : ℝ)) atTop (𝓝 ((1 / 2 : ℝ) - 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [ha.eventually (eventually_ge_atTop 1)] with n hn
    have hp : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
    have hc : (a n : ℝ) ≤ 2 * (((a n + 2) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show a n ≤ 2 * ((a n + 2) / 2) by omega)
    apply (le_div_iff₀ hp).mpr
    have he : ((1 / 2 : ℝ) - 1 / (a n : ℝ)) * (a n : ℝ) = (a n : ℝ) / 2 - 1 := by
      field_simp [ne_of_gt hp]
    rw [he]
    linarith
  · filter_upwards [ha.eventually (eventually_ge_atTop 1)] with n hn
    have hp : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
    have hc : 2 * (((a n + 2) / 2 : ℕ) : ℝ) ≤ (a n : ℝ) + 2 := by
      exact_mod_cast (show 2 * ((a n + 2) / 2) ≤ a n + 2 by omega)
    apply (div_le_iff₀ hp).mpr
    nlinarith

end KroneckerManuscriptInteriorDetails

namespace KroneckerManuscriptGrowthValues
open KroneckerManuscriptTarget KroneckerManuscriptCorollaries KroneckerEndpointRoots
open KroneckerReadableMain KroneckerScopedCanonicalPublishedEuler KroneckerLogic

/-- The exact domain in Definition 10.9 (`def:run-slope-growth`, p. 209), including its different right endpoints. -/
def RunSlopeDomain (m : ℕ) : Set ℝ :=
  if m = 3 then Set.Ico 1 2 else Set.Icc 1 ((m - 2 : ℕ) : ℝ)

theorem runSlopeDomain_interior (m : ℕ) (hm : 3 ≤ m) {r : ℝ}
    (hr : r ∈ RunSlopeDomain m) : r ∈ interior m := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hroot := upperRoot_gt_m_sub_one hmR
  by_cases h3 : m = 3
  · subst m
    have h : 1 ≤ r ∧ r < 2 := by simpa [RunSlopeDomain] using hr
    refine ⟨(lowerRoot_lt_one hmR).trans_le h.1, ?_⟩
    norm_num only [Nat.cast_ofNat]
    norm_num at hroot
    exact h.2.trans hroot
  · have h : 1 ≤ r ∧ r ≤ ((m - 2 : ℕ) : ℝ) := by simpa [RunSlopeDomain, h3] using hr
    have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hcast] at h
    exact ⟨(lowerRoot_lt_one hmR).trans_le h.1, by linarith [h.2]⟩

/-- Definition 10.9. Upsilon is the constructed profile restricted to the manuscript's domain.
Its defining joint limit is verified below; no new limit is postulated. -/
def Upsilon (m : ℕ) (hm : 3 ≤ m) (r : RunSlopeDomain m) : ℝ := profile m hm r

/-- Lemma 10.8 (`lem:run-slope-growth-exists`, p. 207).
Joint convergence on the run-slope domain, including slope one. -/
theorem upsilon_joint (m : ℕ) (hm : 3 ≤ m) (r : RunSlopeDomain m) :
    JointLimit (height (M := family geometry) (m := m)) slope value r (Upsilon m hm r) := by
  have hi := runSlopeDomain_interior m hm r.property
  exact profile_joint m hm r ⟨hi.1.le, hi.2.le⟩

theorem upsilon_positive (m : ℕ) (hm : 3 ≤ m) (r : RunSlopeDomain m) :
    0 < Upsilon m hm r :=
  profile_positive m hm r (runSlopeDomain_interior m hm r.property)

/-- The rational sequence lies in the actual admissible dimension domain. -/
theorem principal_dimension_sequence (m : ℕ) (hm : 3 ≤ m) (r : ℝ)
    (hr : r ∈ Set.Icc 1 ((m : ℝ) / 2)) :
    ∃ x : ℕ → Dimension (family geometry) m,
      (∀ n, 2 ≤ height (x n) ∧ slope (x n) ∈ Set.Ioo 1 ((m : ℝ) / 2)) ∧
      Tendsto (fun n => height (x n)) atTop atTop ∧
      Tendsto (fun n => slope (x n)) atTop (𝓝 r) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a, b, hp, ha, hs⟩ :=
    KroneckerManuscriptInteriorDetails.principal_sequence ((m : ℝ) / 2) r (by linarith) hr
  have allowed : ∀ n, Allowed (family geometry) m (a n) (b n) := by
    intro n
    have hn := hp n
    have hap : 0 < a n := by omega
    have hbp : 0 < b n := by omega
    have hapR : (0 : ℝ) < a n := by exact_mod_cast hap
    have hhalf := (div_lt_iff₀ hapR).mp hn.2.2.2.2
    have hb : 2 * b n ≤ m * a n := by
      exact_mod_cast (show 2 * (b n : ℝ) ≤ (m : ℝ) * a n by linarith)
    have hq := KroneckerManuscriptInteriorDetails.principal_quadratic
      m (a n) (b n) hm hap hn.2.1.le hb
    exact ⟨hap, hbp, hn.2.2.1,
      (nonempty_domain m hm (a n) (b n) hap hbp hn.2.2.1).mpr (by linarith [hq.1, hq.2])⟩
  let x : ℕ → Dimension (family geometry) m := fun n => ⟨(a n, b n), allowed n⟩
  exact ⟨x, (fun n => ⟨(hp n).1, (hp n).2.2.2⟩), ha, hs⟩

/-- The quantitative lower bound on the open principal interval. -/
theorem principal_profile_lower_open (m : ℕ) (hm : 4 ≤ m) (r : ℝ)
    (hr : r ∈ Set.Ioo 1 ((m : ℝ) / 2)) :
    Real.log (m : ℝ) / 2 ≤ profile m (by omega) r := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hhi : r < ((m - 2 : ℕ) : ℝ) := by rw [hcast]; linarith [hr.2]
  have hi : r ∈ interior m :=
    ⟨(lowerRoot_lt_one (by linarith : (2 : ℝ) < m)).trans hr.1,
      hr.2.trans (upperRoot_gt_half (by linarith))⟩
  have hj := KroneckerScopedActualFrameJointTransfer.interior_joint geometry counting m hm r ⟨hr.1, hhi⟩
  have he := KroneckerSplitInteriorPropositions.interior_unique m (by omega) r _ hi hj
  have hb := (KroneckerClosedAlphabetBounds.closed_entropy_bounds m hm r ⟨hr.1.le, hhi.le⟩).1
  simpa only [he, KroneckerSplitInteriorPropositions.interiorProfile] using hb

/-- The closed principal interval includes slope one and, for m=4, slope two. -/
theorem principal_profile_lower (m : ℕ) (hm : 4 ≤ m) (r : ℝ)
    (hr : r ∈ Set.Icc 1 ((m : ℝ) / 2)) :
    Real.log (m : ℝ) / 2 ≤ profile m (by omega) r := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hclosure : closure (Set.Ioo 1 ((m : ℝ) / 2)) = Set.Icc 1 ((m : ℝ) / 2) :=
    closure_Ioo (by linarith)
  apply le_on_closure (principal_profile_lower_open m hm)
  · exact continuous_const.continuousOn
  · rw [hclosure]
    exact (profile_continuous m (by omega)).mono
      (fun s hs => KroneckerEntropyProfile.fundamental_mem_interval m (by omega) s hs)
  · rwa [hclosure]

theorem upsilon_lower (m : ℕ) (hm : 4 ≤ m) (r : RunSlopeDomain m)
    (hr : (r : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2)) :
    Real.log (m : ℝ) / 2 ≤ Upsilon m (by omega) r :=
  principal_profile_lower m hm r hr

/-- Definition 10.11 (`def:upper-bound-functions`, p. 211), item 1, on its printed domain. -/
def NormBinomLogBd (x : Set.Ioo (0 : ℝ) 1) : ℝ := Real.binEntropy x

theorem normBinomLogBd_formula (x : Set.Ioo (0 : ℝ) 1) :
    NormBinomLogBd x = -(x : ℝ) * Real.log (x) - (1 - (x : ℝ)) * Real.log (1 - (x : ℝ)) :=
  KroneckerBinomialEntropy.entropy_formula x

/-- Both inputs of NormBinomLogBd lie in (0,1). -/
theorem normalized_arguments (m : ℕ) (hm : 3 ≤ m) (s : Set.Icc (1 : ℝ) ((m : ℝ) / 2)) :
    (s : ℝ) / m ∈ Set.Ioo 0 1 ∧ 1 / ((m : ℝ) * s) ∈ Set.Ioo 0 1 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs := s.property
  have hm0 : (0 : ℝ) < m := by linarith
  have hs0 : 0 < (s : ℝ) := by linarith [hs.1]
  have hms : 1 < (m : ℝ) * s := by nlinarith [hs.1]
  exact ⟨⟨div_pos hs0 hm0, (div_lt_one hm0).mpr (by linarith [hs.2])⟩,
    ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) * s)).mpr hms⟩⟩

/-- Definition 10.11 (`def:upper-bound-functions`, p. 211), item 2, with the printed domain and both typed arguments. -/
def NormTwoBinomLogBd (m : ℕ) (hm : 3 ≤ m) (s : Set.Icc (1 : ℝ) ((m : ℝ) / 2)) : ℝ :=
  (m : ℝ) * NormBinomLogBd ⟨(s : ℝ) / m, (normalized_arguments m hm s).1⟩ +
    (m : ℝ) * s * NormBinomLogBd ⟨1 / ((m : ℝ) * s), (normalized_arguments m hm s).2⟩

theorem normTwoBinomLogBd_eq (m : ℕ) (hm : 3 ≤ m) (s : Set.Icc (1 : ℝ) ((m : ℝ) / 2)) :
    NormTwoBinomLogBd m hm s = KroneckerEntropyProfile.entropyUpper m s := rfl

/-- Corollary 10.12. The entropy estimate on the principal interval, used for the full upper bound. -/
theorem profile_normTwoBinomLogBd (m : ℕ) (hm : 3 ≤ m) (s : Set.Icc (1 : ℝ) ((m : ℝ) / 2)) :
    profile m hm s ≤ NormTwoBinomLogBd m hm s :=
  KroneckerEntropyProfile.profile_entropy_fundamental m hm s s.property

end KroneckerManuscriptGrowthValues

namespace KroneckerRootCrossRatioOrbit
open KroneckerEndpointRoots KroneckerRootCrossRatio KroneckerRealReflectionIterates

/-- Convert the geometric orbit factor to the printed negative integer power. -/
theorem root_ratio_power {m : ℝ} (hm : 2 < m) (j : ℕ) :
    (lowerRoot m / upperRoot m)^j = upperRoot m ^ (-(2 * (j : ℤ))) := by
  have hu : upperRoot m ≠ 0 := ne_of_gt (upperRoot_positive hm)
  have hl : lowerRoot m = 1 / upperRoot m :=
    (eq_div_iff hu).mpr (root_product hm.le)
  have hratio : lowerRoot m / upperRoot m = upperRoot m ^ (-2 : ℤ) := by
    rw [hl]
    simp [div_eq_mul_inv, zpow_neg, pow_two]
  rw [hratio, ← zpow_natCast, ← zpow_mul]
  congr 1

/-- Lemma 10.2 (`lem:endpoint-ratio-steps`, p. 200), Claim 4(b), with exactly the printed integer exponents, including j = 0. -/
theorem slope_formula_manuscript {m t : ℝ} (hm : 2 < m)
    (ht : t ∈ Set.Ioo (lowerRoot m) (upperRoot m)) (j : ℕ) :
    orbit m t j =
      (lowerRoot m + upperRoot m ^ (1 - 2 * (j : ℤ)) * ratio m t) /
        (1 + upperRoot m ^ (-(2 * (j : ℤ))) * ratio m t) := by
  rw [slope_formula hm ht j, root_ratio_power hm j]
  have hu : upperRoot m ≠ 0 := ne_of_gt (upperRoot_positive hm)
  have he : upperRoot m ^ (1 - 2 * (j : ℤ)) =
      upperRoot m * upperRoot m ^ (-(2 * (j : ℤ))) := by
    rw [sub_eq_add_neg, zpow_add₀ hu, zpow_one]
  rw [he]
  simp only [mul_assoc]

end KroneckerRootCrossRatioOrbit

namespace KroneckerManuscriptCanonicalFrame
open KroneckerFrameIdentity KroneckerPaperPaths KroneckerNaturalPathGradings

/-- A positive representative of the inverse of b modulo a, in natural numbers. -/
theorem inverse_exists {a b : ℕ} (ha : 2 ≤ a) (hc : a.Coprime b) :
    ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ (a : ℤ) ∣ (b : ℤ) * t - 1 := by
  obtain ⟨t, ht, hta, hdiv⟩ := KroneckerFrame.inverse_representative ha hc
  have he : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  refine ⟨t.toNat, by omega, by omega, ?_⟩
  simpa only [he] using hdiv

/-- Definition 2.29. The modular inverse in [1,a-1]; zero outside the stated arithmetic domain. -/
def inverseResidue (a b : ℕ) : ℕ :=
  if h : 2 ≤ a ∧ a.Coprime b then Classical.choose (inverse_exists h.1 h.2) else 0

theorem inverseResidue_spec {a b : ℕ} (ha : 2 ≤ a) (hc : a.Coprime b) :
    1 ≤ inverseResidue a b ∧ inverseResidue a b < a ∧
      (a : ℤ) ∣ (b : ℤ) * inverseResidue a b - 1 := by
  have h : 2 ≤ a ∧ a.Coprime b := ⟨ha, hc⟩
  simpa only [inverseResidue, dite_eq_left h] using
    Classical.choose_spec (inverse_exists ha hc)

/-- The defining congruence and range determine the inverse representative uniquely. -/
theorem inverseResidue_unique {a b t : ℕ} (ha : 2 ≤ a) (hc : a.Coprime b)
    (ht : 1 ≤ t) (hta : t < a) (hdiv : (a : ℤ) ∣ (b : ℤ) * t - 1) :
    t = inverseResidue a b := by
  obtain ⟨hu, hua, hudiv⟩ := inverseResidue_spec ha hc
  obtain ⟨v, hv⟩ := hdiv
  obtain ⟨w, hw⟩ := hudiv
  obtain ⟨x, y, hxy⟩ := hc.isCoprime
  have hd : (b : ℤ) * ((t : ℤ) - inverseResidue a b) = (a : ℤ) * (v - w) := by
    nlinarith [hv, hw]
  have he := congrArg (fun z : ℤ => z * ((t : ℤ) - inverseResidue a b)) hxy
  have hy := congrArg (fun z : ℤ => y * z) hd
  have hdiff : (a : ℤ) ∣ (t : ℤ) - inverseResidue a b := by
    refine ⟨x * ((t : ℤ) - inverseResidue a b) + y * (v - w), ?_⟩
    nlinarith [he, hy]
  obtain ⟨z, hz⟩ := hdiff
  have haZ : (0 : ℤ) < a := by omega
  have hlo : -(a : ℤ) < (t : ℤ) - inverseResidue a b := by omega
  have hhi : (t : ℤ) - inverseResidue a b < (a : ℤ) := by omega
  have hzlo : -1 < z := by
    by_contra h
    have hzle : z ≤ -1 := by omega
    nlinarith [hz, hlo]
  have hzhi : z < 1 := by
    by_contra h
    have hzge : 1 ≤ z := by omega
    nlinarith [hz, hhi]
  have hz0 : z = 0 := by omega
  rw [hz0, mul_zero] at hz
  exact_mod_cast (sub_eq_zero.mp hz)

/-- Definition 2.29(1): a plus the uniquely specified inverse representative. -/
def FrameWidth (a b : ℕ) : ℕ := a + inverseResidue a b

/-- Definition 2.29(1): the quotient is exact for b > a ≥ 2 and coprime dimensions. -/
def FrameHeight (a b : ℕ) : ℕ := (b * FrameWidth a b - 1) / a

theorem frameWidth_formula (a b : ℕ) : FrameWidth a b = a + inverseResidue a b := rfl

/-- The canonical dimensions satisfy the hypotheses of the general frame results. -/
theorem dimensions {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    a < FrameWidth a b ∧ b < FrameHeight a b ∧
      (b : ℤ) * FrameWidth a b - (a : ℤ) * FrameHeight a b = 1 := by
  obtain ⟨p, _, hpa, hpb, t, ht, hta, hd₁⟩ :=
    parameters_exist 3 a b (by decide) ha hab hc
  have hd := p.determinant
  rw [hpa, hpb, hd₁] at hd
  push_cast at hd
  have htdiv : (a : ℤ) ∣ (b : ℤ) * t - 1 := by
    refine ⟨(p.d₂ : ℤ) - b, ?_⟩
    nlinarith [hd]
  have htcanon := inverseResidue_unique ha hc ht hta htdiv
  have hwidth : p.d₁ = FrameWidth a b := by
    simpa only [FrameWidth, htcanon] using hd₁
  have hmul : b * FrameWidth a b = a * p.d₂ + 1 := by
    have hdet := p.determinant
    rw [hpa, hpb, hwidth] at hdet
    have he : (b : ℤ) * FrameWidth a b = (a : ℤ) * p.d₂ + 1 := by linarith
    exact_mod_cast he
  have hheight : FrameHeight a b = p.d₂ := by
    unfold FrameHeight
    rw [hmul, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left _ (by omega : 0 < a)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hpa, hwidth] using p.hd₁
  · rw [hheight]
    simpa only [hpb] using p.hd₂
  · simpa only [hpa, hpb, hwidth, ← hheight] using p.determinant

/-- The displayed height formula, interpreted in the real numbers. -/
theorem frameHeight_formula {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    (FrameHeight a b : ℝ) = ((b : ℝ) * FrameWidth a b - 1) / a := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hd : (b : ℝ) * FrameWidth a b - (a : ℝ) * FrameHeight a b = 1 := by
    exact_mod_cast (dimensions ha hab hc).2.2
  apply (eq_div_iff ha0).mpr
  nlinarith [hd]

theorem frame_conditions {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    a + 1 ≤ FrameWidth a b ∧ b + 1 ≤ FrameHeight a b ∧
      (a : ℤ) * FrameHeight a b - (b : ℤ) * FrameWidth a b = -1 := by
  obtain ⟨h₁, h₂, hd⟩ := dimensions ha hab hc
  exact ⟨by omega, by omega, by linarith⟩

/-- Definition 2.29(2), with the two canonical dimensions as its only parameters. -/
def FrameSlope (a b : ℕ) : ℝ := (FrameHeight a b : ℝ) / FrameWidth a b

theorem frameSlope_formula {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    FrameSlope a b = (b : ℝ) / a - 1 / ((a : ℝ) * FrameWidth a b) := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hw := (dimensions ha hab hc).1
  have hw0 : (FrameWidth a b : ℝ) ≠ 0 := by
    exact_mod_cast (show FrameWidth a b ≠ 0 by omega)
  rw [FrameSlope, frameHeight_formula ha hab hc]
  field_simp [ha0, hw0]

theorem frameSlope_eq_general {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    FrameSlope a b = KroneckerFrameSlope.frameSlope a b (FrameWidth a b) :=
  frameSlope_formula ha hab hc

/-- Definition 2.31 (`def:frame-run`, p. 27) gives the run at the canonical width. -/
def FrameRun (a b : ℕ) : TNEPath := KroneckerManuscriptRun.calU a b (FrameWidth a b)

theorem frameRun_formula {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    FrameRun a b = runPath
      (KroneckerMechanicalWords.mechanicalWord (FrameSlope a b) 0 0 a ++ [1]) 0 := by
  rw [frameSlope_eq_general ha hab hc]
  rfl

/-- Supply the canonical dimensions to every general finite-frame theorem. -/
def parameters (m a b : ℕ) (hm : 3 ≤ m) (ha : 2 ≤ a) (hab : a < b)
    (hc : a.Coprime b) : Parameters where
  m := m
  a := a
  b := b
  d₁ := FrameWidth a b
  d₂ := FrameHeight a b
  k := FrameWidth a b + FrameHeight a b - (a + b + 1)
  hm := hm
  ha := ha
  hab := hab
  coprime := hc
  hd₁ := (dimensions ha hab hc).1
  hd₂ := (dimensions ha hab hc).2.1
  determinant := (dimensions ha hab hc).2.2
  length_eq := by
    have h := frame_conditions ha hab hc
    omega

/-- The grading equivalence of Lemma 2.34 at the manuscript's canonical frame. -/
def frame_grading_equiv (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    ↥(TCG (FrameWidth a b) (FrameHeight a b) a b) ≃
      {f : Grading (FrameRun a b) // ConnectedGrading f ∧ Surp _ f = 0} :=
  KroneckerNaturalFrame.restriction_zero_extension a b (FrameWidth a b) (FrameHeight a b)
    ha hab hc (dimensions ha hab hc).1 (dimensions ha hab hc).2.1 (dimensions ha hab hc).2.2

/-- Proposition 2.35's counting identity with the named canonical run. -/
theorem frame_count (m a b : ℕ) (hm : 3 ≤ m) (ha : 2 ≤ a) (hab : a < b)
    (hc : a.Coprime b) :
    (KroneckerPaperPathGradings.connectedCount m (FrameRun a b) 0 : ℤ) =
      (m : ℤ) * KroneckerManuscriptTarget.euler
        (KroneckerScopedCanonicalPublishedEuler.family KroneckerReadableMain.geometry) m a b := by
  rw [← KroneckerNaturalPathGradings.connectedCount_eq_bounded]
  exact KroneckerManuscriptRun.counting_colored_gradings (parameters m a b hm ha hab hc)

end KroneckerManuscriptCanonicalFrame
