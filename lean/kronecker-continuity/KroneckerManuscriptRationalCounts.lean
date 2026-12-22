import KroneckerPeriodicLimit
import KroneckerSharpMechanicalUpper
import KroneckerRationalFrameLower
import KroneckerNearbyShortFactor
import KroneckerCurrentMechanicalNotation
import KroneckerScopedActualFrameApplication

/-!
# The finite upper and lower counts in Lemma 5.10 (`lem:rational-upper-count`, p. 81) and Lemma 5.11 (`lem:rational-lower-count`, p. 84)

The frame is represented by its list of run heights `frameWord a b d`.
In Definition 2.29 (`def:frame`, p. 26), `d` is the full frame width `a + t`,
where `1 ≤ t < a` and `b*t ≡ 1` modulo `a`. The result below holds for any
`d` satisfying the displayed frame-slope hypotheses. Natural subtraction
expresses the manuscript exponent `max (0, h - BadFactorCount - 1)`.

The theorem `lower_euler` applies the existing frame-count identity to give
the lower bound for the actual Euler characteristic.
-/

set_option autoImplicit false
noncomputable section

namespace KroneckerManuscriptRationalCounts
open KroneckerCurrentMechanicalNotation KroneckerFiniteWindows
open KroneckerMechanicalWords KroneckerMechanicalWindows
open KroneckerFrameSlope KroneckerFrameBadDensity KroneckerFrameWord
open KroneckerWordCounts KroneckerPeriodicWords KroneckerPeriodicBounds
open KroneckerRationalWordRotation KroneckerRationalPeriodAlphabet

/-- Definition 5.3. The list records the q vertical lengths in order. -/
abbrev RatRun (p q : ℕ) : List ℕ := rationalPeriod p q

/-- Definition 5.3 (`def:mechanical-paths`, p. 74).
Part (2). The count for j repetitions of the rational period. -/
abbrev RatCtdColCount (m p q j : ℕ) : ℕ := periodicCount m (RatRun p q) j

/-- Definition 5.3 (`def:mechanical-paths`, p. 74).
Part (2). The rational growth rate for the reduced fraction p/q. -/
abbrev RatRunGrowthRate (m p q : ℕ) : ℝ :=
  KroneckerPeriodicTail.periodicGrowth m (RatRun p q) / q

/-- Lemma 5.10 with its printed finite constants, expressed using run heights.
The hypotheses not needed by the stronger mechanical estimate are retained
for correspondence with the manuscript. -/
theorem upper_count (m p q a b d : ℕ)
    (hm : 3 ≤ m) (hq : 1 < q) (hc : p.Coprime q)
    (hαlo : 1 < (p : ℝ) / q) (hαhi : (p : ℝ) / q < (Mrun m : ℝ))
    (_ha : 2 ≤ a) (_hab : a < b) (_hqa : q ≤ a)
    (hslo : 1 < frameSlope a b d) (_hshi : frameSlope a b d < (Mrun m : ℝ))
    (hclose : |frameSlope a b d - (p : ℝ) / q| < 1 / (q : ℝ)^2) :
    ∃ K : ℕ, K ≤ (q-1)*(Dbad (frameWord a b d) (p : ℤ) q+2) ∧
      q ∣ a+K ∧ runCount m (frameWord a b d) 0 ≤
        periodicCount m (rationalPeriod p q)
          ((a+K)/q+2*⌊(p : ℝ)/(q : ℝ)⌋₊+2*⌈(K : ℝ)/(q : ℝ)⌉₊) := by
  have hbound : (Mrun m : ℝ) ≤ (m-1 : ℕ) := by
    exact_mod_cast Mrun_le_sub_one m hm
  exact KroneckerSharpMechanicalUpper.exact_frame_upper hm p q a b d hq hc
    hαlo.le (hαhi.trans_le hbound) (by linarith) hclose

/-- Lemma 5.10 for the actual Euler family, using the established frame identity. -/
theorem upper_euler (G : KroneckerScopedModuli.Geometry)
    (A : KroneckerScopedActualFrameApplication.Application G)
    (D : KroneckerFrameIdentity.Parameters) (p q : ℕ)
    (hq : 1 < q) (hc : p.Coprime q)
    (hαlo : 1 < (p : ℝ) / q) (hαhi : (p : ℝ) / q < (Mrun D.m : ℝ))
    (hqa : q ≤ D.a) (hslo : 1 < frameSlope D.a D.b D.d₁)
    (hshi : frameSlope D.a D.b D.d₁ < (Mrun D.m : ℝ))
    (hclose : |frameSlope D.a D.b D.d₁ - (p : ℝ) / q| < 1 / (q : ℝ)^2) :
    ∃ K : ℕ, K ≤ (q-1)*(Dbad (frameWord D.a D.b D.d₁) (p : ℤ) q+2) ∧
      q ∣ D.a+K ∧ (D.m : ℤ) * KroneckerManuscriptTarget.euler
        (KroneckerScopedCanonicalPublishedEuler.family G) D.m D.a D.b ≤
        (periodicCount D.m (rationalPeriod p q)
          ((D.a+K)/q+2*⌊(p : ℝ)/(q : ℝ)⌋₊+2*⌈(K : ℝ)/(q : ℝ)⌉₊) : ℤ) := by
  obtain ⟨K,hK,hdiv,hcount⟩ := upper_count D.m p q D.a D.b D.d₁
    D.hm hq hc hαlo hαhi D.ha D.hab hqa hslo hshi hclose
  refine ⟨K,hK,hdiv,?_⟩
  rw [← KroneckerScopedActualFrameApplication.literal_identity G A D]
  exact_mod_cast hcount

/-- Every bad full window of `X` remains a bad full window after appending a run. -/
theorem badWordWindows_le_append (X : List ℕ) (r : ℕ) (p : ℤ) (q : ℕ) :
    badWordWindows X p q ≤ badWordWindows (X ++ [r]) p q := by
  classical
  unfold badWordWindows
  rw [← KroneckerAppendedWindows.old_bad_windows_preserved X r p q]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hbad⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨?_, hbad⟩
  apply Finset.mem_range.mpr
  have hi' := Finset.mem_range.mp hi
  simp only [List.length_append, List.length_singleton]
  omega

/-- Lemma 5.11 after expressing the frame and periodic paths as lists of run heights. -/
theorem lower_count (m p q a b d J : ℕ)
    (hm : 3 ≤ m) (hq : 1 < q) (hc : p.Coprime q)
    (hαlo : 1 < (p : ℝ) / q) (hαhi : (p : ℝ) / q < (Mrun m : ℝ))
    (hslo : 1 < frameSlope a b d) (hshi : frameSlope a b d < (Mrun m : ℝ))
    (hclose : |frameSlope a b d - (p : ℝ) / q| < 1 / (q : ℝ)^2)
    (hJ : 4 ≤ J) (ha : J*q + 5 ≤ a) :
    periodicCount m (rationalPeriod p q) (J-3) ^
      ((a-2)/(J*q+3) - (Dbad (frameWord a b d) (p : ℤ) q + 1)) ≤
      runCount m (frameWord a b d) 0 := by
  have hbound : (Mrun m : ℝ) ≤ (m-1 : ℕ) := by
    exact_mod_cast Mrun_le_sub_one m hm
  have hW := rationalPeriod_legal p q (m-1) hαlo.le (hαhi.le.trans hbound)
  have hne := rationalPeriod_nonempty p q (by omega)
  have hlegal := frameWord_legal a b d (m-1) hslo.le (hshi.le.trans hbound)
  have hH : 1 ≤ (a-2)/(J*(rationalPeriod p q).length+3) := by
    rw [rationalPeriod_length]
    exact KroneckerFrameScaffoldBudget.hole_count_positive a (J*q) ha
  have hphase : ∀ i,
      windowSum (frameSlope a b d) 0 (rationalPeriod p q).length i = (p : ℤ) →
      ∃ j, j ≤ (rationalPeriod p q).length ∧
        mechanicalWord (frameSlope a b d) 0 i (rationalPeriod p q).length =
          (rationalPeriod p q).rotate j := by
    intro i hi
    rw [rationalPeriod_length] at hi
    exact KroneckerNearbyRationalPhase.nearby_good_window_phase
      p q hq hc (frameSlope a b d) 0 i hclose hi
  have hcount := KroneckerFrameScaffoldLower.frame_scaffold_lower
    m hm (rationalPeriod p q) hne hW a b d J (p : ℤ) hJ hH hlegal hphase
  rw [rationalPeriod_length] at hcount
  have hbad := badWordWindows_le_append
    (mechanicalWord (frameSlope a b d) 0 0 a) 1 (p : ℤ) q
  rw [badWordWindows_mechanical _ _ _ _ _ (by linarith)] at hbad
  have hA : 1 ≤ periodicCount m (rationalPeriod p q) (J-3) :=
    periodicCount_pos m hm (rationalPeriod p q) hne hW (J-3) (by omega)
  apply le_trans (Nat.pow_le_pow_right hA ?_) hcount
  change _ - (badWordWindows (mechanicalWord (frameSlope a b d) 0 0 a ++ [1])
    (p : ℤ) q + 1) ≤ _
  omega

/-- Lemma 5.11 for the actual Euler family, using the existing frame-count identity. -/
theorem lower_euler (G : KroneckerScopedModuli.Geometry)
    (A : KroneckerScopedActualFrameApplication.Application G)
    (D : KroneckerFrameIdentity.Parameters) (p q J : ℕ)
    (hq : 1 < q) (hc : p.Coprime q)
    (hαlo : 1 < (p : ℝ) / q) (hαhi : (p : ℝ) / q < (Mrun D.m : ℝ))
    (hslo : 1 < frameSlope D.a D.b D.d₁)
    (hshi : frameSlope D.a D.b D.d₁ < (Mrun D.m : ℝ))
    (hclose : |frameSlope D.a D.b D.d₁ - (p : ℝ) / q| < 1 / (q : ℝ)^2)
    (hJ : 4 ≤ J) (ha : J*q + 5 ≤ D.a) :
    (periodicCount D.m (rationalPeriod p q) (J-3) ^
      ((D.a-2)/(J*q+3) - (Dbad (frameWord D.a D.b D.d₁) (p : ℤ) q + 1)) : ℤ) ≤
      (D.m : ℤ) * KroneckerManuscriptTarget.euler
        (KroneckerScopedCanonicalPublishedEuler.family G) D.m D.a D.b := by
  rw [← KroneckerScopedActualFrameApplication.literal_identity G A D]
  exact_mod_cast lower_count D.m p q D.a D.b D.d₁ J D.hm hq hc
    hαlo hαhi hslo hshi hclose hJ ha

end KroneckerManuscriptRationalCounts
