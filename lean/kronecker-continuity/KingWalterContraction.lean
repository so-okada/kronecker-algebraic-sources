import KingWalterWeight
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! A positive-weight subrepresentation gives a one-parameter family of changes of
basis with bounded arrow matrices and unbounded decrease of the log character.

This argument for the stable comparison in §2.1 comes from the project's
King–Walter experiment. Its role in the proof is described in ../REINEKE.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KingWalterExperiment
open Module KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom
open KingDimcaExperiment
open scoped Matrix.Norms.Elementwise

theorem projection_scale_inverse {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hp : P * P = P) (a b : ℂ) (hab : a * b = 1) :
    (1 + (a - 1) • P) * (1 + (b - 1) • P) = 1 := by
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul,
    add_assoc, ← add_smul, ← add_smul]
  rw [show b - 1 + (a - 1 + (a - 1) * (b - 1)) = 0 by linear_combination hab]
  simp

def projection_scale {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hp : P * P = P) (c : ℝ) (hc : 0 < c) : (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := 1 + ((c : ℂ) - 1) • P
  inv := 1 + ((c : ℂ)⁻¹ - 1) • P
  val_inv := projection_scale_inverse P hp _ _ (mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'))
  inv_val := projection_scale_inverse P hp _ _ (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'))

/-- The determinant calculation also holds for a zero-dimensional summand. -/
theorem projection_scale_det {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin n) ℂ) (hi : C * B = 1) (c : ℂ) :
    Matrix.det (1 + (c - 1) • (B * C)) = c ^ k := by
  rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hi,
    sub_smul, one_smul, add_sub_cancel, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin]

variable (D : Datum) {M : RepSpace D} {e : D.V → ℕ}
  (W : SubrepresentationMatrices D.source D.target D.dimension M e)

def projector (v : D.V) := W.inclusion v * W.retraction v

theorem projector_idem (v : D.V) : projector D W v * projector D W v = projector D W v := by
  unfold projector
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W.retraction v), W.left_inverse, Matrix.one_mul]

theorem projector_invariant (a : D.A) :
    projector D W (D.target a) * (M a * projector D W (D.source a)) =
      M a * projector D W (D.source a) := by
  unfold projector
  rw [← Matrix.mul_assoc (M a), W.invariant, Matrix.mul_assoc,
    Matrix.mul_assoc (W.inclusion (D.target a)), ← Matrix.mul_assoc (W.retraction (D.target a)),
    W.left_inverse, Matrix.one_mul]

def contractGauge (c : ℝ) (hc : 0 < c) : BasisChanges D :=
  fun v => projection_scale (projector D W v) (projector_idem D W v) c hc

def offBlock : RepSpace D :=
  fun a => projector D W (D.target a) * M a - M a * projector D W (D.source a)

theorem offBlock_zero (a : D.A) :
    offBlock D W a * projector D W (D.source a) = 0 := by
  unfold offBlock
  rw [Matrix.sub_mul, Matrix.mul_assoc, projector_invariant, Matrix.mul_assoc, projector_idem,
    sub_self]

theorem contraction_formula (c : ℝ) (hc : 0 < c) :
    basisAction D (contractGauge D W c hc) M = M + ((c : ℂ) - 1) • offBlock D W := by
  apply (gauge_eq_iff D.source D.target D.dimension _ _ _).mpr
  intro a
  let z := (c : ℂ) - 1
  change (1 + z • projector D W (D.target a)) * M a =
    (M a + z • offBlock D W a) * (1 + z • projector D W (D.source a))
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, offBlock_zero, smul_zero, add_zero,
    add_assoc, ← smul_add]
  unfold offBlock
  rw [sub_add_cancel]

theorem contraction_bound (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ‖basisAction D (contractGauge D W c hc) M‖ ≤ ‖M‖ + ‖offBlock D W‖ := by
  have hb : ‖(c : ℂ) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hc')]
    linarith
  rw [contraction_formula]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hb)

theorem logWeight_contract (c : ℝ) (hc : 0 < c) :
    logWeight D (contractGauge D W c hc) =
      ((∑ v, D.weight v * (e v : ℤ) : ℤ) : ℝ) * Real.log c := by
  unfold logWeight
  rw [Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  change _ * Real.log ‖Matrix.det (1 + ((c : ℂ) - 1) • (W.inclusion v * W.retraction v))‖ = _
  rw [projection_scale_det _ _ (W.left_inverse v), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hc.le, Real.log_pow, Int.cast_mul, Int.cast_natCast, mul_assoc]

theorem minimum_weight_nonpos (ha : Acyclic D) (hm : M ∈ minimumSet D)
    (W' : SubrepresentationMatrices D.source D.target D.dimension M e) :
    (∑ v, D.weight v * (e v : ℤ)) ≤ 0 := by
  by_contra! hw
  obtain ⟨g, hg⟩ := compress_ball D ha (‖M‖ + ‖offBlock D W'‖) (by positivity)
  let t := -( |logWeight D g| + 2)
  have ht : t ≤ 0 := neg_nonpos.mpr (by positivity)
  let c := Real.exp t
  have hc : 0 < c := Real.exp_pos _
  have hc' : c ≤ 1 := Real.exp_le_one_iff.mpr ht
  have h := hm.2 (g * contractGauge D W' c hc) (by
    unfold basisAction
    rw [gauge_mul]
    exact hg _ (contraction_bound D W' c hc hc'))
  rw [logWeight_mul, logWeight_contract, show Real.log c = t from Real.log_exp t] at h
  have h1 : 1 ≤ ((∑ v, D.weight v * (e v : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ ∑ v, D.weight v * (e v : ℤ) by omega)
  have h2 := mul_le_mul_of_nonpos_right h1 ht
  unfold t at h h2
  linarith [le_abs_self (logWeight D g)]

theorem minimum_stable (ha : Acyclic D) (hb : Balanced D) (hi : Indivisible D)
    (hm : M ∈ minimumSet D) : stableAt D M := by
  refine ⟨hb, ?_⟩
  intro U hn hp
  let e (v : D.V) := finrank ℂ (U.space v)
  obtain ⟨W'⟩ := subrep_hasMatrixWitness D.source D.target D.dimension M U
  have h : (∑ v, D.weight v * (e v : ℤ)) ≤ 0 := minimum_weight_nonpos D ha hm W'
  refine lt_of_le_of_ne h ?_
  intro he
  have hd : e ≤ D.dimension := by
    intro v
    simpa [Space, e] using (U.space v).finrank_le
  change 0 < ∑ v, e v at hn
  change (∑ v, e v) < _ at hp
  rcases hi e hd he with hz | hf
  · simp [hz] at hn
  · rw [hf] at hp
    exact lt_irrefl _ hp

end KingWalterExperiment
