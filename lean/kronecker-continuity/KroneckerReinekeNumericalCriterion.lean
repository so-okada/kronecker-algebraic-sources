import KroneckerReinekeSeparatedProjection
import KingWalterCharacter

/-! A nonzero positive-weight semi-invariant rules out every subobject
of positive internal weight. Combining this implication with block
nonvanishing identifies the entire numerical and character loci in
the coprime Kronecker range.

For §2.1, compare King (1994), Proposition 3.1. Contracting a subrepresentation
computes the character weight. The internal weight has King's opposite sign.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Reineke.King
open Reineke.Coordinates KingWalterExperiment KroneckerPublishedModuli
open KroneckerKingCharacter KroneckerPublishedIndivisibility KroneckerAllMPublishedDatum
open KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom KingDimcaExperiment Module
open scoped Matrix.Norms.Elementwise

variable {D : Datum} {n : ℕ}

theorem log_factor (g : BasisChanges D) (n : ℕ) :
    Real.log ‖(factor (D := D) g n : ℂ)‖ = -(n : ℝ) * logWeight D g := by
  let u := fun v => determinantUnit D.dimension ℂ g v ^ kingWeight D v
  have hv : (factor (D := D) g n : ℂ) = (∏ v, (u v : ℂ)) ^ n := by
    change (↑((∏ v, u v) ^ n) : ℂ) = _
    rw [Units.val_pow_eq_pow_val]
    exact congrArg (fun z : ℂ => z ^ n) (map_prod (Units.coeHom ℂ) u Finset.univ)
  rw [hv,norm_pow,Real.log_pow,norm_prod,Real.log_prod
    (fun v _ => norm_ne_zero_iff.mpr (u v).ne_zero)]
  have he (v : D.V) : Real.log ‖(u v : ℂ)‖ =
      -((D.weight v : ℝ) * Real.log ‖(g v).val.det‖) := by
    change Real.log ‖(↑(determinantUnit D.dimension ℂ g v ^ kingWeight D v) : ℂ)‖ = _
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow, kingWeight, Int.cast_neg,
      neg_mul]
    rfl
  simp only [he, Finset.sum_neg_distrib, logWeight, mul_neg, neg_mul]

/-- King (1994), Proposition 3.1. Nonvanishing implies King's subrepresentation inequality. -/
theorem nonpositive (f : Form D n) (hn : 0 < n) (M : Ambient D)
    (hf : value (D := D) f.poly M ≠ 0) {e : D.V → ℕ}
    (W : SubrepresentationMatrices D.source D.target D.dimension M e) :
    (∑ v, D.weight v * (e v : ℤ)) ≤ 0 := by
  by_contra! hw
  let F := value (D := D) f.poly
  have hc : Continuous F := by
    have he : Continuous (entries (D := D)) := by
      apply continuous_pi
      intro k
      exact (continuous_apply k.1).matrix_elem k.2.1 k.2.2
    exact (MvPolynomial.continuous_eval f.poly).comp he
  let B := ‖M‖ + ‖offBlock D W‖
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : Ambient D) B).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by unfold B; positivity)) hc.norm.continuousOn
  let t := -( |Real.log ‖F x‖ - Real.log ‖F M‖| + 1)
  have ht : t ≤ 0 := neg_nonpos.mpr (by positivity)
  let c := Real.exp t
  have hc0 : 0 < c := Real.exp_pos _
  let g := contractGauge D W c hc0
  have hle : ‖F (basisAction D g M)‖ ≤ ‖F x‖ :=
    hx (show basisAction D g M ∈ Metric.closedBall (0 : Ambient D) B by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact contraction_bound D W c hc0 (Real.exp_le_one_iff.mpr ht))
  have hF : F (basisAction D g M) = (factor (D := D) g n : ℂ) * F M := f.law g M
  rw [hF,norm_mul] at hle
  have hf' : 0 < ‖F M‖ := norm_pos_iff.mpr hf
  have hg : 0 < ‖(factor (D := D) g n : ℂ)‖ := norm_pos_iff.mpr (factor (D := D) g n).ne_zero
  have h := Real.log_le_log (mul_pos hg hf') hle
  rw [Real.log_mul hg.ne' hf'.ne',log_factor,show logWeight D g = _ from
    logWeight_contract D W c hc0, show Real.log c = t from Real.log_exp t] at h
  have h1 : 1 ≤ ((∑ v, D.weight v * (e v : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ ∑ v, D.weight v * (e v : ℤ) by omega)
  have h2 := mul_le_mul_of_nonpos_right h1 ht
  have h3 := mul_le_mul_of_nonpos_right (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    (le_trans (by simpa only [one_mul] using h2) ht :
      ((∑ v, D.weight v * (e v : ℤ) : ℤ) : ℝ) * t ≤ 0)
  unfold t at h h2 h3
  linarith [le_abs_self (Real.log ‖F x‖ - Real.log ‖F M‖)]

/-- Section 2.1. Coprimality makes the semistability inequality strict on proper nonzero subobjects. -/
theorem character_locus {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (M : Ambient (datum m a b)) :
    stableAt (datum m a b) M ↔
      ∃ n, 0 < n ∧ ∃ f : Form (datum m a b) n, value (D := datum m a b) f.poly M ≠ 0 := by
  constructor
  · intro h
    exact ⟨Block.degree a, Nat.succ_pos _, nonvanishing ha hb ⟨M,h⟩⟩
  · rintro ⟨n,hn,f,hf⟩
    let D := datum m a b
    refine ⟨balanced m a b, ?_⟩
    intro U hu hp
    let e (v : D.V) := finrank ℂ (U.space v)
    obtain ⟨W⟩ := subrep_hasMatrixWitness D.source D.target D.dimension M U
    have h : (∑ v, D.weight v * (e v : ℤ)) ≤ 0 := nonpositive f hn M hf W
    refine lt_of_le_of_ne h ?_
    intro he
    have hd : e ≤ D.dimension := by
      intro v
      simpa [Space,e] using (U.space v).finrank_le
    change 0 < ∑ v, e v at hu
    change (∑ v, e v) < _ at hp
    rcases indivisible m a b hc e hd he with hz | hfull
    · simp [hz] at hu
    · rw [hfull] at hp
      exact lt_irrefl _ hp

end Reineke.King
