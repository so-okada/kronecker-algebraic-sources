import KroneckerAlgebraic.Results
import KroneckerIntegralInteriorCriterion
import Mathlib.RingTheory.Coprime.Lemmas

/-! Theorem 1.1, (1.7)–(1.10), Corollary 1.2 and Proposition 7.1 of `kronecker-algebraic.tex`.
The offset argument uses the continuity project's joint limit and integral interior criterion. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Manuscript
open Filter KroneckerManuscriptCorollaries KroneckerManuscriptTarget KroneckerEndpointRoots
open scoped Topology

/-- The coprime slope function F_m in equation (1.4). -/
abbrev Fm (m : ℕ) (hm : 3 ≤ m) : ℝ → ℝ := profile m hm

/-- NormSlopeFct_m(r) = F_m(r) / sqrt(mr - 1 - r²), equation (1.5). -/
def NormSlope (m : ℕ) (hm : 3 ≤ m) : ℝ → ℝ := normalized m (Fm m hm)

/-- Compatibility abbreviation for the former normalized-slope identifier. -/
abbrev Rm (m : ℕ) (hm : 3 ≤ m) : ℝ → ℝ := NormSlope m hm

/-- Equation (1.3). The rational value of D_m at a rational slope. -/
def DmRat (m : ℕ) (r : ℚ) : ℚ := (m : ℚ) * r - 1 - r ^ 2

@[simp] theorem DmRat_cast (m : ℕ) (r : ℚ) :
    (DmRat m r : ℝ) = discriminant m r := by
  simp [DmRat, discriminant]

/-- Proposition 7.1, with the nonsquare condition stated over ℚ. -/
theorem proposition_7_1 (m : ℕ) (hm : 3 ≤ m) (s s' : ℚ)
    (hs : (s : ℝ) ∈ interior m) (hs' : (s' : ℝ) ∈ interior m)
    (hns : ¬ IsSquare (DmRat m s' / DmRat m s)) :
    NormSlope m hm s ≠ NormSlope m hm s' := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hds := discriminant_pos hmR hs
  have hds' := discriminant_pos hmR hs'
  have hratio : 0 ≤ DmRat m s' / DmRat m s := by
    have h : (0 : ℝ) ≤ ((DmRat m s' / DmRat m s : ℚ) : ℝ) := by
      simpa using (div_pos hds' hds).le
    exact_mod_cast h
  apply normalized_ne_of_algebraic PublishedInputs.gelfond_schneider hds hds'
    (profile_positive m hm _ hs)
    (exp_profile_algebraic_rational_closed m hm s ⟨hs.1.le, hs.2.le⟩)
    (exp_profile_algebraic_rational_closed m hm s' ⟨hs'.1.le, hs'.2.le⟩)
  · apply algebraic_sqrt (div_pos hds' hds).le
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (DmRat m s' / DmRat m s))
  · simpa using (irrational_sqrt_ratCast_iff_of_nonneg hratio).mpr hns

/-- Sequential limit values of R along points of I approaching the endpoint.
The additional conclusions of `corollary_1_2` take I to be the open root interval. -/
def Endpt (R : ℝ → ℝ) (I : Set ℝ) (endpoint : ℝ) : Set ℝ :=
  endpointCluster R I endpoint

/-- Infimum of the normalized slope function on [1,m/2]. -/
def MinNormSlope (m : ℕ) (hm : 3 ≤ m) : ℝ := sInf (NormSlope m hm '' Set.Icc 1 ((m : ℝ) / 2))

/-- Supremum of the normalized slope function on [1,m/2]. -/
def MaxNormSlope (m : ℕ) (hm : 3 ≤ m) : ℝ := sSup (NormSlope m hm '' Set.Icc 1 ((m : ℝ) / 2))

/-- Compatibility abbreviation for the former minimum identifier. -/
abbrev MinRm (m : ℕ) (hm : 3 ≤ m) : ℝ := MinNormSlope m hm

/-- Compatibility abbreviation for the former maximum identifier. -/
abbrev MaxRm (m : ℕ) (hm : 3 ≤ m) : ℝ := MaxNormSlope m hm

/-- Both extrema are attained on [1,m/2]. -/
theorem extrema_attained (m : ℕ) (hm : 3 ≤ m) :
    IsLeast (NormSlope m hm '' Set.Icc 1 ((m : ℝ) / 2)) (MinNormSlope m hm) ∧
    IsGreatest (NormSlope m hm '' Set.Icc 1 ((m : ℝ) / 2)) (MaxNormSlope m hm) := by
  obtain ⟨α, β, _, hαβ, hImage, _⟩ := endpoint_description_proved m hm
  have hmin : MinNormSlope m hm = α := by
    unfold MinNormSlope NormSlope
    rw [hImage, csInf_Icc hαβ.le]
  have hmax : MaxNormSlope m hm = β := by
    unfold MaxNormSlope NormSlope
    rw [hImage, csSup_Icc hαβ.le]
  change IsLeast (normalized m (profile m hm) '' _) _ ∧
    IsGreatest (normalized m (profile m hm) '' _) _
  rw [hImage, hmin, hmax]
  exact ⟨⟨⟨le_rfl, hαβ.le⟩, fun _ h => h.1⟩,
    ⟨⟨hαβ.le, le_rfl⟩, fun _ h => h.2⟩⟩

/-- Theorem 1.1: rational-slope algebraicity on the closed interval. -/
theorem theorem_1_1 (m : ℕ) (hm : 3 ≤ m) :
    ∀ r : ℚ, (r : ℝ) ∈ interval m → IsAlgebraic ℚ (Real.exp (Fm m hm r)) :=
  exp_profile_algebraic_rational_closed m hm

/-- The first conjunct proves Corollary 1.2, nonconstancy on the interior.
The next three conjuncts identify the two endpoint limit sets with
the image of [1,m/2] and with the closed interval between the extrema.
The final two conjuncts also prove that the minimum is positive and
strictly less than the maximum. -/
theorem corollary_1_2 (m : ℕ) (hm : 3 ≤ m) :
    (∃ s ∈ interior m, ∃ t ∈ interior m, NormSlope m hm s ≠ NormSlope m hm t) ∧
    Endpt (NormSlope m hm) (interior m) (lowerRoot m) =
      Endpt (NormSlope m hm) (interior m) (upperRoot m) ∧
    Endpt (NormSlope m hm) (interior m) (upperRoot m) =
      NormSlope m hm '' Set.Icc 1 ((m : ℝ) / 2) ∧
    NormSlope m hm '' Set.Icc 1 ((m : ℝ) / 2) = Set.Icc (MinNormSlope m hm) (MaxNormSlope m hm) ∧
    0 < MinNormSlope m hm ∧ MinNormSlope m hm < MaxNormSlope m hm := by
  obtain ⟨α, β, hα, hαβ, hImage, hLower, hUpper, _⟩ :=
    endpoint_description_proved m hm
  have hmin : MinNormSlope m hm = α := by
    unfold MinNormSlope NormSlope
    rw [hImage, csInf_Icc hαβ.le]
  have hmax : MaxNormSlope m hm = β := by
    unfold MaxNormSlope NormSlope
    rw [hImage, csSup_Icc hαβ.le]
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ∈ interior m :=
    fundamental_subset_interior m hm ⟨le_rfl, by linarith⟩
  have h32 : (3 / 2 : ℝ) ∈ interior m :=
    fundamental_subset_interior m hm ⟨by norm_num, by linarith⟩
  refine ⟨⟨1, h1, 3 / 2, h32, profile_separation m hm PublishedInputs.gelfond_schneider
      (exp_profile_three_half_algebraic m hm)⟩,
    hLower.trans hUpper.symm, hUpper.trans hImage.symm, ?_, ?_, ?_⟩
  · simpa only [hmin, hmax, NormSlope] using hImage
  · simpa only [hmin] using hα
  · simpa only [hmin, hmax] using hαβ

section FixedOffsets
open KroneckerScopedCanonicalPublishedEuler KroneckerReadableMain

/-! ### The coprime specialization of Córdova–Shao [6]

In [6, (1.3)] take M = qℓ, r = p/q, k = m and offsets (u,v). For coprime
dimensions [6, (2.6)] expresses the index as an Euler characteristic.
The conjecture is in [6, §5]. We use Eₘ from (1.2) in the coprime limit (1.7).
The manuscript cites [7, 8, 10, 14] on p. 2 for related works. -/

/-- Indices in (1.7), p. 2. Both dimensions must be positive and coprime. -/
def offsetFilter (p q : ℕ) (u v : ℤ) : Filter ℤ :=
  atTop ⊓ Filter.principal {ℓ : ℤ | 0 < (q : ℤ) * ℓ + u ∧ 0 < (p : ℤ) * ℓ + v ∧
    IsCoprime ((q : ℤ) * ℓ + u) ((p : ℤ) * ℓ + v)}

/-- The normalized logarithm in (1.7). On `offsetFilter`, conversion to ℕ
preserves both integer dimensions. The denominator is qℓ. -/
def offsetLog (m p q : ℕ) (u v ℓ : ℤ) : ℝ :=
  Real.log (euler (family geometry) m ((q : ℤ) * ℓ + u).toNat
    ((p : ℤ) * ℓ + v).toNat : ℝ) / ((q : ℝ) * ℓ)

private theorem offset_ge (a : ℕ) (ha : 0 < a) (w : ℤ) (N : ℕ) :
    ∀ᶠ ℓ : ℤ in atTop, (N : ℤ) ≤ (a : ℤ) * ℓ + w := by
  filter_upwards [eventually_ge_atTop (0 : ℤ), eventually_ge_atTop ((N : ℤ) - w)] with ℓ hℓ h
  have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) hℓ
  omega

/-- Nonvacuity of (1.7) for arbitrary integer offsets with qv − pu ≠ 0. -/
theorem offsetFilter_neBot (p q : ℕ) (u v : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (hΔ : (q : ℤ) * v - (p : ℤ) * u ≠ 0) :
    (offsetFilter p q u v).NeBot := by
  obtain ⟨c, d, hcd⟩ := Nat.isCoprime_iff_coprime.mpr hc.symm
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((offset_ge q hq u 1).and (offset_ge p hp v 1))
  unfold offsetFilter
  apply frequently_mem_iff_neBot.mp
  apply frequently_atTop.mpr
  intro N
  -- At ℓ = b + kΔ, the two shifted dimensions have Bézout coefficients
  -- c + pk and d − qk. Taking k = Δt works for either sign of Δ.
  let Δ := (q : ℤ) * v - (p : ℤ) * u
  let b := 1 - c * u - d * v
  let t := max 0 (max N M - b)
  let k := Δ * t
  let ℓ := b + k * Δ
  have hℓ : max N M ≤ ℓ := by
    have hsq : 1 ≤ Δ ^ 2 := by
      have : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
      omega
    have ht : t ≤ k * Δ := calc
      t = 1 * t := (one_mul t).symm
      _ ≤ Δ ^ 2 * t := mul_le_mul_of_nonneg_right hsq (le_max_left _ _)
      _ = k * Δ := by unfold k; ring
    have hb : max N M - b ≤ t := le_max_right _ _
    unfold ℓ
    omega
  obtain ⟨ha, hb⟩ := hM ℓ ((le_max_right _ _).trans hℓ)
  refine ⟨ℓ, (le_max_left _ _).trans hℓ, ?_, ?_, ?_⟩
  · omega
  · omega
  refine ⟨c + (p : ℤ) * k, d - (q : ℤ) * k, ?_⟩
  calc
    _ = (c * q + d * p) * ℓ + c * u + d * v - k * Δ := by unfold Δ; ring
    _ = 1 := by rw [hcd]; unfold ℓ b; ring

/-- Equation (1.9). Both ratios converge along the full integer tail. -/
theorem offset_normalization (p q : ℕ) (u v : ℤ) (hq : 0 < q) :
    Tendsto (fun ℓ : ℤ => ((p : ℝ) * ℓ + v) / ((q : ℝ) * ℓ + u)) atTop (𝓝 ((p : ℝ) / q)) ∧
    Tendsto (fun ℓ : ℤ => ((q : ℝ) * ℓ + u) / ((q : ℝ) * ℓ)) atTop (𝓝 1) := by
  have scale (a : ℕ) (w : ℤ) :
      Tendsto (fun ℓ : ℤ => ((a : ℝ) * ℓ + w) / ℓ) atTop (𝓝 (a : ℝ)) := by
    have hw : Tendsto (fun ℓ : ℤ => (w : ℝ) / ℓ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_intCast_atTop_atTop
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℤ => (a : ℝ)) atTop (𝓝 (a : ℝ))).add hw
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℤ)] with ℓ hℓ
    have hn : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    change (a : ℝ) + (w : ℝ) / ℓ = ((a : ℝ) * ℓ + w) / ℓ
    rw [add_div, mul_div_cancel_right₀ _ hn]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · apply ((scale p v).div (scale q u) hq').congr'
    filter_upwards [eventually_gt_atTop (0 : ℤ)] with ℓ hℓ
    exact div_div_div_cancel_right₀ (show (ℓ : ℝ) ≠ 0 by exact_mod_cast hℓ.ne')
      ((p : ℝ) * ℓ + v) ((q : ℝ) * ℓ + u)
  · have h := (scale q u).div_const (q : ℝ)
    rw [div_self hq'] at h
    exact h.congr fun ℓ => (div_mul_eq_div_div_swap ((q : ℝ) * ℓ + u) (q : ℝ) (ℓ : ℝ)).symm

private theorem offset_cast {a : ℕ} {w ℓ : ℤ} (h : 0 < (a : ℤ) * ℓ + w) :
    (((a : ℤ) * ℓ + w).toNat : ℝ) = (a : ℝ) * ℓ + w := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- Equations (1.7)–(1.8). Apply (1.4) to all sufficiently large positive
coprime pairs, then change the denominator using (1.9). -/
private theorem offset_tendsto (m p q : ℕ) (hm : 3 ≤ m) (u v : ℤ) (hq : 0 < q)
    (hr : (p : ℝ) / q ∈ interior m) :
    Tendsto (offsetLog m p q u v) (offsetFilter p q u v) (𝓝 (Fm m hm ((p : ℝ) / q))) := by
  let a (ℓ : ℤ) := ((q : ℤ) * ℓ + u).toNat
  let b (ℓ : ℤ) := ((p : ℤ) * ℓ + v).toNat
  obtain ⟨hs, hn⟩ := offset_normalization p q u v hq
  have hj := profile_joint m hm ((p : ℝ) / q) ⟨hr.1.le, hr.2.le⟩
  have hv : Tendsto (fun ℓ => Real.log (euler (family geometry) m (a ℓ) (b ℓ) : ℝ) / a ℓ)
      (offsetFilter p q u v) (𝓝 (Fm m hm ((p : ℝ) / q))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, N, hN⟩ := hj ε hε
    unfold offsetFilter
    apply eventually_inf_principal.mpr
    filter_upwards [offset_ge q hq u N, hs.eventually_mem (Ioo_mem_nhds hr.1 hr.2),
      (Metric.tendsto_nhds.mp hs) δ hδ] with ℓ hheight hi hdist
    rintro ⟨ha, hb, hc⟩
    have ha' : 0 < a ℓ := by unfold a; omega
    have hb' : 0 < b ℓ := by unfold b; omega
    have hc' : Nat.Coprime (a ℓ) (b ℓ) := by
      apply Nat.isCoprime_iff_coprime.mp
      unfold a b
      rwa [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le]
    have he : (b ℓ : ℝ) / a ℓ = ((p : ℝ) * ℓ + v) / ((q : ℝ) * ℓ + u) := by
      unfold b a
      rw [offset_cast hb, offset_cast ha]
    have hneg := (KroneckerIntegralInteriorCriterion.criterion m hm (a ℓ) (b ℓ) ha').mp
      (by rw [he]; exact hi)
    have hA : Allowed (family geometry) m (a ℓ) (b ℓ) :=
      ⟨ha', hb', hc', (nonempty_domain m hm _ _ ha' hb' hc').mpr (hneg.le.trans zero_le_one)⟩
    apply hN ⟨(a ℓ, b ℓ), hA⟩
    · change N ≤ a ℓ
      unfold a
      omega
    · change dist ((b ℓ : ℝ) / a ℓ) ((p : ℝ) / q) < δ
      rwa [he]
  have h := hv.mul (hn.mono_left (show offsetFilter p q u v ≤ atTop from inf_le_left))
  rw [mul_one] at h
  apply h.congr'
  unfold offsetFilter
  apply eventually_inf_principal.mpr
  exact Eventually.of_forall fun ℓ hℓ => by
    obtain ⟨ha, _, _⟩ := hℓ
    have hpos : (0 : ℝ) < (a ℓ : ℝ) := by
      exact_mod_cast (show 0 < a ℓ by unfold a; omega)
    change Real.log (euler (family geometry) m (a ℓ) (b ℓ) : ℝ) / a ℓ *
      (((q : ℝ) * ℓ + u) / ((q : ℝ) * ℓ)) = offsetLog m p q u v ℓ
    rw [← show (a ℓ : ℝ) = (q : ℝ) * ℓ + u from offset_cast ha]
    exact div_mul_div_cancel₀ hpos.ne'

/-- Equations (1.7)–(1.10), p. 2. The restricted filter is nontrivial and
its unique limit is Fₘ(p/q), independently of u and v. Its exponential is algebraic. -/
theorem coprime_offset (m p q : ℕ) (hm : 3 ≤ m) (u v : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (hr : (p : ℝ) / q ∈ interior m)
    (hΔ : (q : ℤ) * v - (p : ℤ) * u ≠ 0) :
    (offsetFilter p q u v).NeBot ∧
    (∀ L : ℝ, Tendsto (offsetLog m p q u v) (offsetFilter p q u v) (𝓝 L) ↔
      L = Fm m hm ((p : ℝ) / q)) ∧
    IsAlgebraic ℚ (Real.exp (Fm m hm ((p : ℝ) / q))) := by
  have hne := offsetFilter_neBot p q u v hp hq hc hΔ
  have h := offset_tendsto m p q hm u v hq hr
  refine ⟨hne, fun L => ⟨fun hL => tendsto_nhds_unique hL h, ?_⟩, ?_⟩
  · rintro rfl
    exact h
  · have he : (((p : ℚ) / q : ℚ) : ℝ) = (p : ℝ) / q := by simp
    rw [← he]
    apply KroneckerAlgebraic.Manuscript.theorem_1_1 m hm ((p : ℚ) / q)
    rw [he]
    exact ⟨hr.1.le, hr.2.le⟩

end FixedOffsets
end KroneckerAlgebraic.Manuscript
