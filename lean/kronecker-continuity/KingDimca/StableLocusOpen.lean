import StableOrbitClosed
import StabilityMatrixWitness
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The stable locus is open in the actual matrix parameter space. Subspaces of
each fixed dimension are represented by orthonormal frames. The frame space
is compact, and invariance is a closed matrix equation. This proves the
topological local-closedness input without a semialgebraic quotient theorem.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Module Set KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom
open scoped BigOperators ComplexConjugate

theorem gram_eq_one_iff_orthonormal {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℂ) :
    B.conjTranspose * B = 1 ↔
      Orthonormal ℂ (fun j => WithLp.toLp 2 (B.transpose j)) := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h i j
    rw [inner_matrix_col_col, h]
    rfl
  · intro h
    ext i j
    simpa only [inner_matrix_col_col, Matrix.one_apply] using h i j

/-- A basis of a coordinate subspace whose ambient Euclidean columns are
orthonormal. The original coordinate space keeps its existing norm. -/
theorem exists_orthonormal_subspace_basis {n : ℕ}
    (U : Submodule ℂ (Space n)) :
    ∃ b : Basis (Fin (finrank ℂ U)) ℂ U,
      Orthonormal ℂ (fun i => WithLp.toLp 2 (b i : Space n)) := by
  let E : Space n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (WithLp.linearEquiv 2 ℂ (Space n)).symm
  let S := U.map E.toLinearMap
  let bE : OrthonormalBasis (Fin (finrank ℂ U)) ℂ S :=
    (stdOrthonormalBasis ℂ S).reindex (finCongr (E.finrank_map_eq U))
  let b := bE.toBasis.map (E.submoduleMap U).symm
  refine ⟨b, ?_⟩
  have h := bE.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  have heq : (fun i => WithLp.toLp 2 (b i : Space n)) =
      (fun i => (bE i : EuclideanSpace ℂ (Fin n))) := by
    funext i
    change E (E.symm (bE i)) = (bE i : EuclideanSpace ℂ (Fin n))
    exact E.apply_symm_apply _
  rw [heq]
  exact h

variable {V A : Type} (s t : A → V) (d : V → ℕ)

/-- Choose an orthonormal inclusion for every vertex subspace of an actual
subrepresentation. The retraction and arrow matrices are included explicitly. -/
theorem subrep_hasOrthonormalMatrixWitness (M : Family s t d ℂ)
    (U : Subrep (toRepresentation s t d M)) :
    ∃ W : SubrepresentationMatrices s t d M (fun v => finrank ℂ (U.space v)),
      ∀ v, (W.inclusion v).conjTranspose * W.inclusion v = 1 := by
  classical
  choose b hb using fun v => exists_orthonormal_subspace_basis (U.space v)
  let e : V → ℕ := fun v => finrank ℂ (U.space v)
  let E (v : V) : U.space v ≃ₗ[ℂ] Space (e v) := (b v).equivFun
  let B (v : V) : Space (e v) →ₗ[ℂ] Space (d v) :=
    (U.space v).subtype.comp (E v).symm.toLinearMap
  have hB (v : V) : Function.Injective (B v) :=
    Subtype.val_injective.comp (E v).symm.injective
  let H (a : A) : Space (e (s a)) →ₗ[ℂ] Space (e (t a)) :=
    (E (t a)).toLinearMap.comp
      ((((toRepresentation s t d M).arrow a).comp (B (s a))).codRestrict (U.space (t a))
        (fun x => U.invariant a _ ((E (s a)).symm x).property))
  let W : SubrepresentationMatrices s t d M e := {
    inclusion := fun v => LinearMap.toMatrix' (B v)
    retraction := fun v => LinearMap.toMatrix' (B v).leftInverse
    arrow := fun a => LinearMap.toMatrix' (H a)
    left_inverse := by
      intro v
      apply Matrix.toLin'.injective
      simpa using
        LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr (hB v))
    invariant := by
      intro a
      apply Matrix.toLin'.injective
      ext x
      simp [B, H, toRepresentation]
  }
  refine ⟨W, fun v => (gram_eq_one_iff_orthonormal _).mpr ?_⟩
  convert hb v using 1
  funext j
  apply WithLp.ofLp_injective
  funext i
  simp [W, B, E, LinearMap.toMatrix'_apply, Matrix.transpose_apply]

/-- All vertex frames, with their ordinary finite product topology. -/
abbrev Frames (e : V → ℕ) := ∀ v, Fin (e v) → EuclideanSpace ℂ (Fin (d v))

def frameMatrix {n k : ℕ} (B : Fin k → EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin n) (Fin k) ℂ := fun i j => B j i

def orthonormalFrames (e : V → ℕ) : Set (Frames d e) :=
  {B | ∀ v, Orthonormal ℂ (B v)}

theorem continuous_frameMatrix {n k : ℕ} :
    Continuous (frameMatrix : (Fin k → EuclideanSpace ℂ (Fin n)) →
      Matrix (Fin n) (Fin k) ℂ) := by
  apply continuous_matrix
  intro i j
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) i).comp (continuous_apply j)

theorem frameMatrix_gram {n k : ℕ} (B : Fin k → EuclideanSpace ℂ (Fin n))
    (hB : Orthonormal ℂ B) : (frameMatrix B).conjTranspose * frameMatrix B = 1 := by
  apply (gram_eq_one_iff_orthonormal _).mpr
  convert hB using 1
  funext j
  apply WithLp.ofLp_injective
  rfl

theorem isClosed_orthonormalFrames (e : V → ℕ) :
    IsClosed (orthonormalFrames d e) := by
  classical
  simp only [orthonormalFrames, orthonormal_iff_ite, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq
      (((continuous_apply i).comp (continuous_apply v :
        Continuous (fun B : Frames d e => B v))).inner
        ((continuous_apply j).comp (continuous_apply v))) continuous_const

variable [Fintype V]

theorem isCompact_orthonormalFrames (e : V → ℕ) :
    IsCompact (orthonormalFrames d e) := by
  refine (isCompact_closedBall (0 : Frames d e) 1).of_isClosed_subset
    (isClosed_orthonormalFrames d e) ?_
  intro B hB
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro v
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  exact le_of_eq ((hB v).norm_eq_one i)

/-- Invariance after eliminating all arrow-coordinate witnesses. -/
def frameResidual (e : V → ℕ) (M : Family s t d ℂ) (B : Frames d e) :=
  fun a => M a * frameMatrix (B (s a)) -
    frameMatrix (B (t a)) * (frameMatrix (B (t a))).conjTranspose *
      (M a * frameMatrix (B (s a)))

omit [Fintype V] in
theorem continuous_frameResidual (e : V → ℕ) :
    Continuous (fun p : Family s t d ℂ × Frames d e => frameResidual s t d e p.1 p.2) := by
  apply continuous_pi
  intro a
  have hM := (continuous_apply a).comp (continuous_fst :
    Continuous (Prod.fst : Family s t d ℂ × Frames d e → _))
  have hS := continuous_frameMatrix.comp ((continuous_apply (s a)).comp
    (continuous_snd : Continuous (Prod.snd : Family s t d ℂ × Frames d e → _)))
  have hT := continuous_frameMatrix.comp ((continuous_apply (t a)).comp
    (continuous_snd : Continuous (Prod.snd : Family s t d ℂ × Frames d e → _)))
  exact (hM.matrix_mul hS).sub ((hT.matrix_mul hT.matrix_conjTranspose).matrix_mul
    (hM.matrix_mul hS))

def subrepDimensionLocus (e : V → ℕ) : Set (Family s t d ℂ) :=
  {M | ∃ U : Subrep (toRepresentation s t d M), ∀ v, finrank ℂ (U.space v) = e v}

omit [Fintype V] in
theorem mem_subrepDimensionLocus_iff (e : V → ℕ) (M : Family s t d ℂ) :
    M ∈ subrepDimensionLocus s t d e ↔
      ∃ B ∈ orthonormalFrames d e, frameResidual s t d e M B = 0 := by
  constructor
  · rintro ⟨U, hU⟩
    have he : (fun v => finrank ℂ (U.space v)) = e := funext hU
    subst e
    obtain ⟨W, hW⟩ := subrep_hasOrthonormalMatrixWitness s t d M U
    let B : Frames d (fun v => finrank ℂ (U.space v)) :=
      fun v j => WithLp.toLp 2 ((W.inclusion v).transpose j)
    have hB (v : V) : frameMatrix (B v) = W.inclusion v := rfl
    refine ⟨B, fun v => (gram_eq_one_iff_orthonormal _).mp (hW v), ?_⟩
    funext a
    simp only [frameResidual, hB, Pi.zero_apply, sub_eq_zero]
    rw [W.invariant a]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W.inclusion (t a)).conjTranspose
      (W.inclusion (t a)) (W.arrow a), hW, Matrix.one_mul]
  · rintro ⟨B, hB, hR⟩
    let W : SubrepresentationMatrices s t d M e := {
      inclusion := fun v => frameMatrix (B v)
      retraction := fun v => (frameMatrix (B v)).conjTranspose
      arrow := fun a => (frameMatrix (B (t a))).conjTranspose *
        M a * frameMatrix (B (s a))
      left_inverse := fun v => frameMatrix_gram (B v) (hB v)
      invariant := by
        intro a
        have ha := sub_eq_zero.mp (congrFun hR a)
        simpa only [frameResidual, Matrix.mul_assoc] using ha
    }
    exact ⟨W.toSubrep, W.toSubrep_finrank⟩

theorem isClosed_subrepDimensionLocus (e : V → ℕ) :
    IsClosed (subrepDimensionLocus s t d e) := by
  have h := isClosed_exists_mem_compact_eq (orthonormalFrames d e)
    (isCompact_orthonormalFrames d e)
    (fun p : Family s t d ℂ × Frames d e => frameResidual s t d e p.1 p.2)
    (continuous_frameResidual s t d e) 0
  convert h using 1
  ext M
  exact mem_subrepDimensionLocus_iff s t d e M

/-- Stability is open for fixed dimensions and integer weights. The arrow
type can be infinite; the vertex type is finite. -/
theorem isOpen_stableLocus (θ : V → ℤ) :
    IsOpen {M : Family s t d ℂ | Stable θ (toRepresentation s t d M)} := by
  classical
  by_cases hb : (∑ v, θ v * (d v : ℤ)) = 0
  · let Bad := {e : (∀ v, Fin (d v + 1)) //
      0 < ∑ v, (e v).val ∧ (∑ v, (e v).val) < ∑ v, d v ∧
        0 ≤ ∑ v, θ v * ((e v).val : ℤ)}
    have heq : {M : Family s t d ℂ | Stable θ (toRepresentation s t d M)} =
        ⋂ e : Bad, (subrepDimensionLocus s t d (fun v => (e.val v).val))ᶜ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro h e hU
        obtain ⟨U, hU⟩ := hU
        have hn : 0 < size U := by simpa only [size, hU] using e.property.1
        have hp : size U < ∑ v, d v := by simpa only [size, hU] using e.property.2.1
        have hw := h.2 U hn hp
        have hw' : weight θ U < 0 := hw
        simp only [weight, hU] at hw'
        exact (not_lt_of_ge e.property.2.2) hw'
      · intro h
        apply (stable_iff_matrixWitness s t d M θ).mpr
        refine ⟨hb, ?_⟩
        intro e W hn hp
        by_contra hw
        let bad : Bad := ⟨e, hn, hp, le_of_not_gt hw⟩
        exact h bad ⟨W.toSubrep, W.toSubrep_finrank⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun e =>
      (isClosed_subrepDimensionLocus s t d (fun v => (e.val v).val)).isOpen_compl
  · have heq : {M : Family s t d ℂ | Stable θ (toRepresentation s t d M)} = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hb h.1
    rw [heq]
    exact isOpen_empty

end KingDimcaExperiment

#print axioms KingDimcaExperiment.subrep_hasOrthonormalMatrixWitness
#print axioms KingDimcaExperiment.isClosed_subrepDimensionLocus
#print axioms KingDimcaExperiment.isOpen_stableLocus
