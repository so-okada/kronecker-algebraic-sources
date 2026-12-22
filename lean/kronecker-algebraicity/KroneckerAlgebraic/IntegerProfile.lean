import KroneckerAlgebraic.Main
/-! Integer growth and algebraicity for Lemmas 6.18 and 6.22, including m = 4, k = 2. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open Filter KroneckerManuscriptCorollaries KroneckerManuscriptTarget
open KroneckerPeriodicWords KroneckerPeriodicTail KroneckerWordCounts
open scoped Topology

theorem closed_entropy_integer (m k : ℕ) (hm : 4 ≤ m)
    (hk : 1 ≤ k ∧ k ≤ m - 2) :
    KroneckerClosedAlphabetEntropy.entropy m k = periodicGrowth m [k] := by
  obtain ⟨x⟩ := KroneckerLogic.approaching_nonempty
    (KroneckerLegalFrameDomain.height (m := m)) KroneckerLegalFrameDomain.slope
    (KroneckerLegalFrameApproximable.legal_integer_approximable m k hk)
  exact tendsto_nhds_unique
    (KroneckerLogic.jointLimit_sequence _ _ _
      (KroneckerClosedAlphabetEntropy.closed_entropy_joint m hm k
        ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩) x.val x.property.1 x.property.2)
    (KroneckerLogic.jointLimit_sequence _ _ _
      (KroneckerLegalIntegerJoint.legal_integer_joint m k hm hk) x.val x.property.1 x.property.2)

/-- Lemma 6.18, Claim 2. Here k is the integer slope s, including m = 4, s = 2.
The joint limits identify the growth of the one-entry period [s]. The
calculation of FrameRun(n, sn − 1) on pp. 102–103 is checked separately
in `audit/ManuscriptUpdates.lean`. -/
theorem profile_integer_periodic (m k : ℕ) (hm : 3 ≤ m)
    (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    profile m hm k = periodicGrowth m [k] := by
  have hm4 : 4 ≤ m := by omega
  have hf : (k : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2) := by
    constructor
    · exact_mod_cast (show 1 ≤ k by omega)
    · have h : (2 : ℝ) * k ≤ m := by exact_mod_cast hkm
      linarith
  have hi := fundamental_subset_interior m hm hf
  rw [← closed_entropy_integer m k hm4 ⟨by omega, by omega⟩]
  apply profile_eq_of_joint m hm _ _ ⟨hi.1.le, hi.2.le⟩
  by_cases hm' : m = 4
  · subst m
    have hk' : k = 2 := by omega
    subst k
    exact KroneckerScopedActualFourBoundary.four_joint
      KroneckerReadableMain.geometry KroneckerReadableMain.counting
  · apply KroneckerScopedActualFrameJointTransfer.interior_joint
      KroneckerReadableMain.geometry KroneckerReadableMain.counting m hm4
    exact ⟨by exact_mod_cast (show 1 < k by omega),
      by exact_mod_cast (show k < m - 2 by omega)⟩

/-- Lemma 6.22 for integer slopes in the fundamental interval. -/
theorem exp_profile_algebraic_integer (m k : ℕ) (hm : 3 ≤ m)
    (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    IsAlgebraic ℚ (Real.exp (profile m hm k)) := by
  have hL : 0 < (runWord [k]).length := by simp [runWord, KroneckerStack.runShape]
  have hleg : ∀ r ∈ [k], 1 ≤ r ∧ r ≤ m - 1 := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    omega
  have hrad := (periodicCountSeries_radius m hm [k] (by simp) hleg).expand
    (runWord [k]).length hL
  rw [periodicCountSeries_eq_mk, ← profile_integer_periodic m k hm hk hkm] at hrad
  have hn : ∀ n, 0 ≤ PowerSeries.coeff n
      (PowerSeries.expand (runWord [k]).length hL.ne'
        (PowerSeries.mk fun n => (periodicCount m [k] n : ℚ))) :=
    coeff_expand_nonneg _ _ hL (fun n => by simp only [PowerSeries.coeff_mk]; positivity)
  exact exp_algebraic_of_series algebraic_radius_proved 1 (runWord [k]).length
    (by omega) hL
    (periodic_edge_series_algebraic PublishedInputs.notarantonio_yurkevich
      m (by omega) [k] hL) hn hrad (by simp)

end KroneckerAlgebraic
