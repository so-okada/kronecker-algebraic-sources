import KingWalterFrames
import KingWalterSublevels
import KingWalterContraction

/-! Compactness of the stable orbit space for balanced, weight-indivisible acyclic
data. The estimate uses every positive cut in all simultaneous singular bases.

This argument for the stable comparison in §2.1 comes from the project's
King–Walter experiment. Its role in the proof is described in ../REINEKE.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerApplicationScope KroneckerRingQuiverFamilies
open KroneckerStableOrbitEuler
open scoped Matrix.Norms.Elementwise Topology

def comparisonPairs (D : Datum) (M : RepSpace D) : Set (RepSpace D × RepSpace D) :=
  (fun p : FrameMatrices D × FrameMatrices D × RepSpace D =>
    (rotate D p.1 M, rotate D p.2.1 p.2.2)) ''
      (rotations D ×ˢ (rotations D ×ˢ Metric.closedBall 0 1))

theorem comparisonPairs_compact (D : Datum) (M : RepSpace D) :
    IsCompact (comparisonPairs D M) := by
  have h := compact_rotations D
  exact (h.prod (h.prod (isCompact_closedBall (0 : RepSpace D) 1))).image
    (((continuous_rotate D).comp (continuous_fst.prodMk continuous_const)).prodMk
      ((continuous_rotate D).comp continuous_snd))

def crossing (D : Datum) (S : Selection D) (k : ℝ) : Set (RepSpace D × RepSpace D) :=
  {p | ∃ a i j, j ∈ S (D.source a) ∧ i ∉ S (D.target a) ∧
    ‖p.2 a i j‖ < Real.exp k * ‖p.1 a i j‖}

theorem crossing_open (D : Datum) (S : Selection D) (k : ℝ) :
    IsOpen (crossing D S k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨a, i, j, hj, hi, he⟩
  have hc : Continuous (fun M : RepSpace D => ‖M a i j‖) :=
    ((continuous_apply a).matrix_elem i j).norm
  exact Filter.mem_of_superset ((isOpen_lt (hc.comp continuous_snd)
    (continuous_const.mul (hc.comp continuous_fst))).mem_nhds he)
      fun _ h => ⟨a, i, j, hj, hi, h⟩

theorem crossing_mono (D : Datum) (S : Selection D) : Monotone (crossing D S) := by
  rintro k l h p ⟨a, i, j, hj, hi, he⟩
  exact ⟨a, i, j, hj, hi, he.trans_le
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg _))⟩

theorem uniform_cut (D : Datum) {M : RepSpace D} (hs : stableAt D M) (S : Selection D) :
    ∃ k : ℝ, 0 ≤ k ∧ (0 < selectedWeight D S → comparisonPairs D M ⊆ crossing D S k) := by
  by_cases hw : 0 < selectedWeight D S
  · have hcover : comparisonPairs D M ⊆ ⋃ k, crossing D S k := by
      rintro _ ⟨⟨Q, U, N⟩, ⟨hq, _, _⟩, rfl⟩
      obtain ⟨a, i, j, hj, hi, hn⟩ := positive_cut D (stable_rotate D hq hs) S hw
      let b := ‖rotate D U N a i j‖
      let c := ‖rotate D Q M a i j‖
      have hc : 0 < c := norm_pos_iff.mpr hn
      refine Set.mem_iUnion.mpr ⟨Real.log (b / c + 1), a, i, j, hj, hi, ?_⟩
      change b < Real.exp (Real.log (b / c + 1)) * c
      exact (div_lt_iff₀ hc).mp ((lt_add_one _).trans_le (Real.le_exp_log _))
    obtain ⟨k, hk⟩ := (comparisonPairs_compact D M).elim_directed_cover (crossing D S)
      (crossing_open D S) hcover (crossing_mono D S).directed_le
    exact ⟨max 0 k, le_max_left _ _, fun _ => hk.trans (crossing_mono D S (le_max_right _ _))⟩
  · exact ⟨0, le_rfl, fun h => (hw h).elim⟩

theorem uniform_all_cuts (D : Datum) {M : RepSpace D} (hs : stableAt D M) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ S : Selection D, 0 < selectedWeight D S →
      comparisonPairs D M ⊆ crossing D S k := by
  classical
  choose k hk he using uniform_cut D hs
  refine ⟨∑ S, k S, Finset.sum_nonneg fun S _ => hk S, fun S h => ?_⟩
  exact (he S h).trans (crossing_mono D S (Finset.single_le_sum
    (f := k) (fun T _ => hk T) (Finset.mem_univ S)))

theorem ratio_log_lt {r s a b k : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : 0 ≤ b)
    (he : r * a = b * s) (hc : b < Real.exp k * a) :
    Real.log r < Real.log s + k := by
  have ha : 0 < a := pos_of_mul_pos_right (hb.trans_lt hc) (Real.exp_pos _).le
  have h : r * a < Real.exp k * s * a := by
    rw [he, mul_right_comm (Real.exp k)]
    exact mul_lt_mul_of_pos_right hc hs
  rw [add_comm, Real.log_lt_iff_lt_exp hr, Real.exp_add, Real.exp_log hs]
  exact lt_of_mul_lt_mul_right h ha.le

theorem stable_cost_bound (D : Datum) (ha : Acyclic D) {M : RepSpace D}
    (hs : stableAt D M) : BddBelow (costs D M) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨k, hk, hcut⟩ := uniform_all_cuts D hs
  let c (v : D.V) := (l v : ℝ) * k
  refine ⟨∑ v, (D.weight v : ℝ) * ∑ _i : Fin (D.dimension v), c v, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨Q, U, r, hQ, hU, hr, he, hd⟩ := singular_change D g M
  let p : Levels D := fun v i => Real.log (r v i) - c v
  have hm : (rotate D Q M, rotate D U (basisAction D g M)) ∈ comparisonPairs D M :=
    ⟨(Q, U, basisAction D g M), ⟨hQ, hU, Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hg)⟩, rfl⟩
  have hw (x : ℝ) : selectedWeight D (sublevel D p x) ≤ 0 := by
    by_contra! hpos
    obtain ⟨a, i, j, hj, hi, hratio⟩ := hcut _ hpos hm
    have hlow : p (D.source a) j ≤ x := (Finset.mem_filter.mp hj).2
    have hhigh : x < p (D.target a) i := lt_of_not_ge fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h := ratio_log_lt (hr _ _) (hr _ _) (norm_nonneg _) (he a i j) hratio
    have hl' : (l (D.source a) : ℝ) + 1 ≤ l (D.target a) := by exact_mod_cast hl a
    have hh := mul_le_mul_of_nonneg_right hl' hk
    unfold p c at hlow hhigh
    linarith
  have h := filtration_nonneg D hs.1 p hw
  simp only [p, Finset.sum_sub_distrib, mul_sub] at h
  rw [sub_nonneg] at h
  unfold logWeight
  simp_rw [hd]
  exact h

/-- The same compact subset meets all stable orbits. -/
theorem compact_representatives (D : Datum) (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) :
    ∃ K : Set (RepSpace D), IsCompact K ∧ (∀ M ∈ K, stableAt D M) ∧
      ∀ M, stableAt D M → ∃ g : BasisChanges D, basisAction D g M ∈ K :=
  ⟨minimumSet D, minimumSet_compact D, fun _ h => minimum_stable D ha hb hi h,
    fun M hs => meets_minimumSet D ha M (stable_cost_bound D ha hs)⟩

theorem presentation_compact (D : Datum) (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) {Y : TopCat.{0}} (P : Presentation D Y) : CompactSpace Y := by
  obtain ⟨K, hk, hs, hm⟩ := compact_representatives D ha hb hi
  let f : K → StableFamily D.source D.target D.dimension D.weight := fun M => ⟨M.val, hs _ M.property⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  have hsur : Function.Surjective (P.project ∘ f) := by
    intro y
    obtain ⟨M, rfl⟩ := P.quotient.surjective y
    obtain ⟨g, hg⟩ := hm M.val M.property
    exact ⟨⟨basisAction D g M.val, hg⟩, ((P.fibers M _).mpr ⟨g, rfl⟩).symm⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact hsur.compactSpace (P.quotient.continuous.comp hf)

theorem canonical_compact (D : Datum) (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) : CompactSpace (canonical D) :=
  presentation_compact D ha hb hi (KroneckerScopedCanonicalGeometry.canonicalPresentation D)

theorem moduli_compact (G : Geometry) (D : Datum) [Covered D] (hb : Balanced D)
    (hi : Indivisible D) : CompactSpace (G.space D) :=
  presentation_compact D (covered_acyclic D) hb hi (G.presentation D)

end KingWalterExperiment
