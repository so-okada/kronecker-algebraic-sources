import KingDimcaProof
import StableQuotientTopology
import StableLocusOpen
import KroneckerStableMatrixKernelCover
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith

/-! A compact set of approximate minima for the logarithm of the weight character.
The strict inequality in the comparison ball makes the set of minima closed.

This argument for the stable comparison in §2.1 comes from the project's
King–Walter experiment. Its role in the proof is described in ../REINEKE.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom
open scoped Matrix.Norms.Elementwise

abbrev RepSpace (D : Datum) := Family D.source D.target D.dimension ℂ
abbrev BasisChanges (D : Datum) := Gauge D.dimension ℂ

def basisAction (D : Datum) : BasisChanges D → RepSpace D → RepSpace D :=
  gauge D.source D.target D.dimension

def stableAt (D : Datum) (M : RepSpace D) : Prop :=
  Stable D.weight (toRepresentation D.source D.target D.dimension M)

def logWeight (D : Datum) (g : BasisChanges D) : ℝ :=
  ∑ v, (D.weight v : ℝ) * Real.log ‖(g v).val.det‖

theorem det_unit_ne {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

theorem logWeight_mul (D : Datum) (g h : BasisChanges D) :
    logWeight D (g * h) = logWeight D g + logWeight D h := by
  unfold logWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (det_unit_ne _)) (norm_ne_zero_iff.mpr (det_unit_ne _)),
    mul_add]

def diagonalUnit {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := Matrix.diagonal (fun i => (r i : ℂ))
  inv := Matrix.diagonal (fun i => (r i : ℂ)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have he : ∀ i, (r i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hr i).ne'
    simp [he]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have he : ∀ i, (r i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hr i).ne'
    simp [he]

def rankScale (D : Datum) (r : D.V → ℕ) (c : ℝ) (hc : 0 < c) : BasisChanges D :=
  fun v => diagonalUnit (fun _ => c ^ r v) (fun _ => pow_pos hc _)

/-- One change of bases sends a whole bounded set of representations inside the
unit ball. Acyclicity provides the strictly increasing vertex function. -/
theorem compress_ball (D : Datum) (ha : Acyclic D) (B : ℝ) (hb : 0 ≤ B) :
    ∃ g : BasisChanges D, ∀ M : RepSpace D, ‖M‖ ≤ B → ‖basisAction D g M‖ < 1 := by
  obtain ⟨r, hr⟩ := ha
  let c := (B + 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (by linarith)
  have h1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hB : c * B < 1 := (inv_mul_lt_iff₀ (by linarith : 0 < B + 2)).mpr (by linarith)
  refine ⟨rankScale D r c hc, fun M hM => ?_⟩
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro a
  apply (Matrix.norm_lt_iff zero_lt_one).mpr
  intro i j
  have hij : ‖M a i j‖ ≤ B := (Matrix.norm_le_iff hb).mp
    ((pi_norm_le_iff_of_nonneg hb).mp hM a) i j
  have hp : c ^ r (D.target a) ≤ c * c ^ r (D.source a) := by
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_of_le_one hc.le h1 (hr a)
  change ‖(Matrix.diagonal (fun _ : Fin (D.dimension (D.target a)) => ((c ^ r (D.target a) : ℝ) : ℂ)) * M a *
    Matrix.diagonal (fun _ : Fin (D.dimension (D.source a)) => ((c ^ r (D.source a) : ℝ) : ℂ)⁻¹)) i j‖ < 1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_pos hc _).le,
    Real.norm_of_nonneg (pow_pos hc _).le, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hc _), one_mul]
  calc
    _ ≤ (c * c ^ r (D.source a)) * B := mul_le_mul hp hij (norm_nonneg _) (by positivity)
    _ = c * B * c ^ r (D.source a) := by ring
    _ < c ^ r (D.source a) := mul_lt_of_lt_one_left (pow_pos hc _) hB

def costs (D : Datum) (M : RepSpace D) : Set ℝ :=
  {x | ∃ g : BasisChanges D, ‖basisAction D g M‖ ≤ 1 ∧ logWeight D g = x}

def minimumSet (D : Datum) : Set (RepSpace D) :=
  {M | ‖M‖ ≤ 1 ∧ ∀ g : BasisChanges D, ‖basisAction D g M‖ < 1 → -1 ≤ logWeight D g}

theorem minimumSet_compact (D : Datum) : IsCompact (minimumSet D) := by
  have hs : IsClosed (minimumSet D) := by
    have he : minimumSet D = {M : RepSpace D | ‖M‖ ≤ 1} ∩
        ⋂ g : BasisChanges D, {M : RepSpace D | 1 ≤ ‖basisAction D g M‖ ∨ -1 ≤ logWeight D g} := by
      ext M
      simp only [minimumSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        imp_iff_not_or, not_lt]
    rw [he]
    refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun g => ?_)
    have hc : Continuous (basisAction D g) :=
      KroneckerGaugeFamilyHomeomorphism.continuous_gauge D.source D.target D.dimension g
    have h1 : IsClosed {M : RepSpace D | 1 ≤ ‖basisAction D g M‖} :=
      isClosed_le continuous_const hc.norm
    have h2 : IsClosed {_M : RepSpace D | -1 ≤ logWeight D g} :=
      isClosed_le continuous_const continuous_const
    exact h1.union h2
  exact (isCompact_closedBall (0 : RepSpace D) 1).of_isClosed_subset hs fun M hM =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hM.1)

theorem meets_minimumSet (D : Datum) (ha : Acyclic D) (M : RepSpace D)
    (hb : BddBelow (costs D M)) : ∃ g : BasisChanges D, basisAction D g M ∈ minimumSet D := by
  obtain ⟨h, hh⟩ := compress_ball D ha ‖M‖ (norm_nonneg M)
  have hn : (costs D M).Nonempty := ⟨_, h, (hh M le_rfl).le, rfl⟩
  obtain ⟨x, ⟨g, hg, rfl⟩, hx⟩ :=
    exists_lt_of_csInf_lt hn (show sInf (costs D M) < sInf (costs D M) + 1 by linarith)
  refine ⟨g, hg, ?_⟩
  intro k hk
  have he : basisAction D (k * g) M = basisAction D k (basisAction D g M) :=
    gauge_mul D.source D.target D.dimension k g M
  have hl : sInf (costs D M) ≤ logWeight D (k * g) :=
    csInf_le hb ⟨k * g, by rw [he]; exact hk.le, rfl⟩
  rw [logWeight_mul] at hl
  linarith

end KingWalterExperiment
