import KingWalterWeight
import Mathlib.Analysis.Matrix.PosDef

/-! Singular bases for each vertex matrix. All choices are pointwise. The set of
simultaneous changes between orthonormal frames is compact by the project lemma
`KingDimcaExperiment.isCompact_orthonormalFrames`.

This argument for the stable comparison in §2.1 comes from the project's
King–Walter experiment. Its role in the proof is described in ../REINEKE.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom
open KingDimcaExperiment
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

theorem orthogonal_det {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (hq : Qᴴ * Q = 1) :
    ‖Q.det‖ = 1 := by
  have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => ‖X.det‖) hq
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star,
    Matrix.det_one, norm_one] at h
  nlinarith [norm_nonneg Q.det]

theorem gram_spectrum {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i),
      Qᴴ * Q = 1 ∧ (g.val * Q)ᴴ * (g.val * Q) =
        (diagonalUnit r hr).valᴴ * (diagonalUnit r hr).val := by
  have hg : Matrix.PosDef (g.valᴴ * g.val) := by
    apply (Matrix.posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.mpr (det_unit_ne g)) (det_unit_ne g)
  let Q := hg.1.eigenvectorUnitary.val
  let r := fun i => Real.sqrt (hg.1.eigenvalues i)
  have hr : ∀ i, 0 < r i := fun i => Real.sqrt_pos.mpr (hg.eigenvalues_pos i)
  refine ⟨Q, r, hr, hg.1.eigenvectorUnitary.property.1, ?_⟩
  have hd : Qᴴ * (g.valᴴ * g.val) * Q =
      Matrix.diagonal (fun i => ((hg.1.eigenvalues i : ℝ) : ℂ)) := by
    have h := hg.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  calc
    _ = Qᴴ * (g.valᴴ * g.val) * Q := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hd]
      change _ = (Matrix.diagonal (fun i => (r i : ℂ)))ᴴ * Matrix.diagonal _
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      change _ = star (r i : ℂ) * (r i : ℂ)
      have hstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := by simp
      rw [hstar, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (hg.eigenvalues_pos i).le).symm

theorem singular_bases {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ∃ (Q U : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℝ),
      Qᴴ * Q = 1 ∧ Uᴴ * U = 1 ∧ (∀ i, 0 < r i) ∧
      g.val * Q = U * Matrix.diagonal (fun i => (r i : ℂ)) ∧
      Real.log ‖g.val.det‖ = ∑ i, Real.log (r i) := by
  obtain ⟨Q, r, hr, hq, h⟩ := gram_spectrum g
  let R := diagonalUnit r hr
  let U := g.val * Q * R.inv
  have hu : Uᴴ * U = 1 := by
    calc
      _ = R.invᴴ * ((g.val * Q)ᴴ * (g.val * Q)) * R.inv := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (R.val * R.inv)ᴴ * (R.val * R.inv) := by
        rw [h]
        simp only [R, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [R.val_inv, Matrix.conjTranspose_one, one_mul]
  have he : g.val * Q = U * R.val := by
    unfold U
    rw [Matrix.mul_assoc, R.inv_val, Matrix.mul_one]
  refine ⟨Q, U, r, hq, hu, hr, he, ?_⟩
  have hd := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => ‖X.det‖) he
  rw [Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, orthogonal_det Q hq,
    orthogonal_det U hu, mul_one, one_mul] at hd
  rw [hd]
  change Real.log ‖(Matrix.diagonal (fun i => (r i : ℂ))).det‖ = _
  rw [Matrix.det_diagonal, norm_prod]
  simp only [Complex.norm_real, Real.norm_of_nonneg (hr _).le]
  exact Real.log_prod fun i _ => (hr i).ne'

abbrev FrameMatrices (D : Datum) :=
  ∀ v, Matrix (Fin (D.dimension v)) (Fin (D.dimension v)) ℂ

def rotations (D : Datum) : Set (FrameMatrices D) := {Q | ∀ v, (Q v)ᴴ * Q v = 1}

theorem compact_rotations (D : Datum) : IsCompact (rotations D) := by
  let f : Frames D.dimension D.dimension → FrameMatrices D := fun B v => frameMatrix (B v)
  have hc : Continuous f := continuous_pi fun v => continuous_frameMatrix.comp (continuous_apply v)
  have he : rotations D = f '' orthonormalFrames D.dimension D.dimension := by
    ext Q
    constructor
    · intro h
      refine ⟨fun v j => WithLp.toLp 2 ((Q v).transpose j), ?_, rfl⟩
      exact fun v => (gram_eq_one_iff_orthonormal _).mp (h v)
    · rintro ⟨B, hB, rfl⟩
      exact fun v => frameMatrix_gram _ (hB v)
  rw [he]
  exact (isCompact_orthonormalFrames D.dimension D.dimension).image hc

def rotate (D : Datum) (Q : FrameMatrices D) (M : RepSpace D) : RepSpace D :=
  fun a => (Q (D.target a))ᴴ * M a * Q (D.source a)

theorem continuous_rotate (D : Datum) :
    Continuous (fun y : FrameMatrices D × RepSpace D => rotate D y.1 y.2) := by
  apply continuous_pi
  intro a
  have h (v : D.V) : Continuous (fun y : FrameMatrices D × RepSpace D => y.1 v) :=
    (continuous_apply v).comp continuous_fst
  exact ((h _).matrix_conjTranspose.matrix_mul ((continuous_apply a).comp continuous_snd)).matrix_mul
    (h _)

theorem rotation_other_inverse (D : Datum) {Q : FrameMatrices D} (hq : Q ∈ rotations D)
    (v : D.V) : Q v * (Q v)ᴴ = 1 := mul_eq_one_comm.mp (hq v)

theorem stable_rotate (D : Datum) {Q : FrameMatrices D} (hq : Q ∈ rotations D)
    {M : RepSpace D} (hs : stableAt D M) : stableAt D (rotate D Q M) := by
  let g : BasisChanges D :=
    fun v => ⟨(Q v)ᴴ, Q v, hq v, rotation_other_inverse D hq v⟩
  exact ((gaugeIso D.source D.target D.dimension g M).stable_iff D.weight).mp hs

/-- The singular values act diagonally after rotating both the initial and
the transformed representations. -/
theorem singular_change (D : Datum) (g : BasisChanges D) (M : RepSpace D) :
    ∃ (Q U : FrameMatrices D) (r : ∀ v, Fin (D.dimension v) → ℝ),
      Q ∈ rotations D ∧ U ∈ rotations D ∧ (∀ v i, 0 < r v i) ∧
      (∀ a i j, r (D.target a) i * ‖rotate D Q M a i j‖ =
        ‖rotate D U (basisAction D g M) a i j‖ * r (D.source a) j) ∧
      (∀ v, Real.log ‖(g v).val.det‖ = ∑ i, Real.log (r v i)) := by
  choose Q U r hq hu hr he hd using fun v => singular_bases (g v)
  refine ⟨Q, U, r, hq, hu, hr, ?_, hd⟩
  intro a i j
  let R (v : D.V) := Matrix.diagonal (fun k => (r v k : ℂ))
  let N := basisAction D g M
  have hg : (g (D.target a)).val * M a = N a * (g (D.source a)).val :=
    (gauge_eq_iff D.source D.target D.dimension g M N).mp rfl a
  have ht (v : D.V) : (U v)ᴴ * (g v).val = R v * (Q v)ᴴ := by
    calc
      _ = (U v)ᴴ * ((g v).val * Q v) * (Q v)ᴴ := by
        simp only [Matrix.mul_assoc, rotation_other_inverse D (Q := Q) hq, Matrix.mul_one]
      _ = _ := by rw [he, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hm : R (D.target a) * rotate D Q M a = rotate D U N a * R (D.source a) := by
    unfold rotate
    calc
      _ = (R (D.target a) * (Q (D.target a))ᴴ) * M a * Q (D.source a) := by
        simp only [Matrix.mul_assoc]
      _ = (U (D.target a))ᴴ * ((g (D.target a)).val * M a) * Q (D.source a) := by
        rw [← ht]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg]; simp only [Matrix.mul_assoc, he, R]
  have h := congrArg (fun L => ‖L i j‖) hm
  change ‖(R (D.target a) * rotate D Q M a) i j‖ = ‖(rotate D U N a * R (D.source a)) i j‖ at h
  simpa only [R, Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hr _ _).le] using h

end KingWalterExperiment
