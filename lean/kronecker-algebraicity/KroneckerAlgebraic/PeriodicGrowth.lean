import KroneckerAlgebraic.IntegerProfile
import KroneckerAlgebraic.RationalProfile
import KroneckerManuscriptCurrentNotation

set_option autoImplicit false

/-! Lemmas 6.2, 6.18, 6.19, and 6.20: rational run lengths, positive counts, and
growth on (1,m/2], including denominator one. Lemma 6.21 gives the edge radius,
its bounds and its algebraicity on this domain. Lemma 6.22 is exposed with
the manuscript's natural numerator and denominator. -/
noncomputable section
namespace KroneckerAlgebraic
open Filter KroneckerManuscriptCorollaries KroneckerManuscriptTarget
open KroneckerRationalWordRotation KroneckerRationalPeriodAlphabet
open KroneckerPeriodicWords KroneckerPeriodicTail
open scoped Topology

/-- Definition 6.1, including slope one. -/
def RatRunPairs : Set (ℕ × ℕ) :=
  {a | 0 < a.1 ∧ 0 < a.2 ∧ Nat.Coprime a.1 a.2 ∧ a.2 ≤ a.1}

/-- Definition 6.1 uses the continuity paper's one-based rational run lengths.
These specialize `MechRunLen` to slope `p/q` and intercept zero.
Definition 6.3 constructs the rational run from these entries.
The finite list used for periodic counting has the same entries.
For positive n, Definition 6.6 writes `RatCtdColCount` for the count on the nth power.
The continuity function is `KroneckerPeriodicWords.periodicCount`. -/
theorem rationalPeriod_eq_RatRunLen (p q : ℕ) :
    rationalPeriod p q = List.ofFn (fun i : Fin q =>
      KroneckerManuscriptCurrentNotation.RatRunLen p q (i.val + 1)) := by
  simp only [rationalPeriod, KroneckerMechanicalWords.mechanicalWord,
    Nat.zero_add, KroneckerManuscriptCurrentNotation.RatRunLen_succ]

theorem rationalPeriod_one (p : ℕ) : rationalPeriod p 1 = [p] := by
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp (rationalPeriod_length p 1)
  have hs := rationalPeriod_sum p 1 (by omega)
  rw [hk, List.sum_singleton] at hs
  simpa only [hs] using hk

/-- Lemma 6.2. Coprimality is unnecessary. The one-based manuscript
domain is included in the total Lean definition, which also permits i = 0. -/
theorem rationalRunLen_floor_or_ceil (p q i : ℕ) (hq : 0 < q) (hpq : q ≤ p) :
    ((KroneckerManuscriptCurrentNotation.RatRunLen p q i : ℤ) = ⌊(p : ℝ) / q⌋ ∨
      (KroneckerManuscriptCurrentNotation.RatRunLen p q i : ℤ) = ⌈(p : ℝ) / q⌉) ∧
    (1 : ℤ) ≤ ⌊(p : ℝ) / q⌋ ∧ (1 : ℤ) ≤ ⌈(p : ℝ) / q⌉ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 1 ≤ (p : ℝ) / q := by
    apply (le_div_iff₀ hqR).mpr
    simpa only [one_mul] using (show (q : ℝ) ≤ p by exact_mod_cast hpq)
  have hcast : (KroneckerManuscriptCurrentNotation.RatRunLen p q i : ℤ) =
      KroneckerMechanicalRuns.mechanicalRun ((p : ℝ) / q) 0 (i - 1) :=
    KroneckerMechanicalWords.natRun_cast _ _ _ (by linarith)
  have hb : ⌊(p : ℝ) / q⌋ ≤
        (KroneckerManuscriptCurrentNotation.RatRunLen p q i : ℤ) ∧
      (KroneckerManuscriptCurrentNotation.RatRunLen p q i : ℤ) ≤ ⌈(p : ℝ) / q⌉ := by
    rw [hcast, KroneckerMechanicalBounds.mechanical_run_increment]
    exact KroneckerMechanicalBounds.floor_increment_integer_bounds _ _ _ _
      (Int.floor_le _) (Int.le_ceil _)
  have hc : ⌈(p : ℝ) / q⌉ ≤ ⌊(p : ℝ) / q⌋ + 1 := by
    apply Int.ceil_le.mpr
    simpa only [Int.cast_add, Int.cast_one] using (Int.lt_floor_add_one ((p : ℝ) / q)).le
  have hf : (1 : ℤ) ≤ ⌊(p : ℝ) / q⌋ := Int.le_floor.mpr (by simpa using hs)
  constructor
  · omega
  · exact ⟨hf, hf.trans (hb.1.trans hb.2)⟩

/-- Lemma 6.19, Claim 2, for every run index. This stronger form also covers
integer slopes and slope one, without a coprimality assumption. -/
theorem rationalRunLen_fundamental_bounds (m p q i : ℕ) (hm : 3 ≤ m)
    (hlo : 1 ≤ (p : ℝ) / q) (hhi : (p : ℝ) / q ≤ (m : ℝ) / 2) :
    1 ≤ KroneckerManuscriptCurrentNotation.RatRunLen p q i ∧
      KroneckerManuscriptCurrentNotation.RatRunLen p q i ≤ m - 1 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hupper : (p : ℝ) / q ≤ (m - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith
  exact KroneckerMechanicalWords.natRun_legal _ _ (i - 1) (m - 1) hlo hupper

/-- Lemmas 6.18, 6.19, and 6.20: the rational count is at least one for every
positive n. The integer case is q = 1; no coprimality assumption is needed.
The definition at n = 0 is zero, so the hypothesis 1 ≤ n is essential. -/
theorem periodic_count_ge_one_fundamental (m p q n : ℕ) (hm : 3 ≤ m)
    (hq : 0 < q) (hlo : 1 ≤ (p : ℝ) / q)
    (hhi : (p : ℝ) / q ≤ (m : ℝ) / 2) (hn : 1 ≤ n) :
    1 ≤ periodicCount m (rationalPeriod p q) n := by
  have hW : ∀ r ∈ rationalPeriod p q, 1 ≤ r ∧ r ≤ m - 1 := by
    rw [rationalPeriod_eq_RatRunLen]
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact rationalRunLen_fundamental_bounds m p q (i.val + 1) hm hlo hhi
  exact KroneckerPeriodicBounds.periodicCount_pos m hm (rationalPeriod p q)
    (rationalPeriod_nonempty p q hq) hW n hn

/-- Definition 6.17 and Lemma 6.20. The rational period has growth q F_m(p/q). -/
theorem periodicGrowth_eq_coprimeSlope (m p q : ℕ) (hm : 3 ≤ m)
    (hq : 0 < q) (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q ≤ (m : ℝ) / 2) :
    periodicGrowth m (rationalPeriod p q) =
      (q : ℝ) * profile m hm ((p : ℝ) / q) := by
  by_cases hq1 : q = 1
  · subst q
    have hp : 2 ≤ p := by
      simp only [Nat.cast_one, div_one] at hlo
      exact_mod_cast (show (1 : ℝ) < p from hlo)
    have hpm : 2 * p ≤ m := by
      simp only [Nat.cast_one, div_one] at hhi
      exact_mod_cast (show (2 : ℝ) * p ≤ m by linarith)
    simpa only [rationalPeriod_one, Nat.cast_one, div_one, one_mul] using
      (profile_integer_periodic m p hm hp hpm).symm
  · have hupper := noninteger_fundamental_lt_Mrun m p q hm (by omega) hc hhi
    have hf := profile_rational_periodic m p q hm (by omega) hc hlo hupper
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simpa only [mul_comm] using ((eq_div_iff hq0).mp hf).symm

/-- Lemma 6.20, Claims 2 and 3: the logarithmic limit is q F_m(p/q), a positive real number.
The integer case includes m = 4 and p/q = 2. -/
theorem periodic_count_limit_fundamental (m p q : ℕ) (hm : 3 ≤ m)
    (hq : 0 < q) (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q ≤ (m : ℝ) / 2) :
    Tendsto (fun n : ℕ => Real.log (periodicCount m (rationalPeriod p q) n : ℝ) / n)
      atTop (𝓝 ((q : ℝ) * profile m hm ((p : ℝ) / q))) ∧
    0 < (q : ℝ) * profile m hm ((p : ℝ) / q) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hupper : (p : ℝ) / q ≤ (m - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith
  constructor
  · have h := KroneckerPeriodicLimit.periodicLog_limit m hm (rationalPeriod p q)
      (rationalPeriod_nonempty p q hq) (rationalPeriod_legal p q (m - 1) hlo.le hupper)
    rw [periodicGrowth_eq_coprimeSlope m p q hm hq hc hlo hhi] at h
    exact h
  · exact mul_pos (by exact_mod_cast hq)
      (profile_positive m hm _ (fundamental_subset_interior m hm ⟨hlo.le, hhi⟩))

/-- Lemma 6.21, Claims 1–3, on CoprimePair((1, m/2]) of Definition 6.1.
The exponent uses the edge period p + q, including when q = 1. -/
theorem rationalEdgeSeries_radius_fundamental (m p q : ℕ) (hm : 3 ≤ m)
    (hq : 0 < q) (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q ≤ (m : ℝ) / 2) :
    let ρ := Real.exp (-((q : ℝ) * profile m hm ((p : ℝ) / q)) / (p + q : ℕ))
    PositiveRadius (rationalEdgeSeries m p q hq) ρ ∧
      (0 < ρ ∧ ρ < 1) ∧ IsAlgebraic ℚ ρ := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hupper : (p : ℝ) / q ≤ (m - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith
  have hg := periodicCountSeries_radius m hm (rationalPeriod p q)
    (rationalPeriod_nonempty p q hq) (rationalPeriod_legal p q (m - 1) hlo.le hupper)
  rw [periodicGrowth_eq_coprimeSlope m p q hm hq hc hlo hhi] at hg
  have hr := hg.expand (p + q) (by omega)
  have hp := (periodic_count_limit_fundamental m p q hm hq hc hlo hhi).2
  refine ⟨hr, ⟨hr.1, Real.exp_lt_one_iff.mpr ?_⟩, ?_⟩
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) (by positivity)
  · exact algebraic_radius_proved (rationalEdgeSeries m p q hq) _
      (rationalEdgeSeries_algebraic PublishedInputs.notarantonio_yurkevich m p q (by omega) hq)
      (rationalEdgeSeries_nonneg m p q hq) hr

/-- Lemma 6.22, as a single assertion on the complete manuscript domain.
This specializes the rational fundamental-interval theorem, including q = 1. -/
theorem exp_profile_algebraic_rational_run (m p q : ℕ) (hm : 3 ≤ m)
    (hlo : 1 < (p : ℝ) / q) (hhi : (p : ℝ) / q ≤ (m : ℝ) / 2) :
    IsAlgebraic ℚ (Real.exp (profile m hm ((p : ℝ) / q))) := by
  have hr : (((p : ℚ) / q : ℚ) : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2) := by
    simpa only [Set.mem_Icc, Rat.cast_div, Rat.cast_natCast] using And.intro hlo.le hhi
  simpa only [Rat.cast_div, Rat.cast_natCast] using
    exp_profile_algebraic_fundamental m hm ((p : ℚ) / q) hr

/-- Lemma 6.2 on the parameter set of Definition 6.1. -/
theorem ratRunPairs_length {p q : ℕ} (h : (p, q) ∈ RatRunPairs) (i : ℕ) (_hi : 0 < i) :
    ((KroneckerManuscriptCurrentNotation.RatRunLen p q i : ℤ) = ⌊(p : ℝ) / q⌋ ∨
      (KroneckerManuscriptCurrentNotation.RatRunLen p q i : ℤ) = ⌈(p : ℝ) / q⌉) ∧
    (1 : ℤ) ≤ ⌊(p : ℝ) / q⌋ ∧ (1 : ℤ) ≤ ⌈(p : ℝ) / q⌉ :=
  rationalRunLen_floor_or_ceil p q i h.2.1 h.2.2.2

end KroneckerAlgebraic
