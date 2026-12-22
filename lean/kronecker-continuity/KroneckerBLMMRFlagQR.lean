import KingWalterFrames
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Unitary triangularization in a prescribed coordinate order

Take the columns in order of increasing rank under the permutation.
After Gram–Schmidt, put the resulting orthonormal vectors back in
the original column positions. The adjoint of their frame matrix
then makes every entry below the prescribed diagonal vanish.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open InnerProductSpace KingDimcaExperiment
open scoped Matrix

theorem qr_ordered {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (e : Fin n ≃ Fin n) :
    ∃ Q : Matrix (Fin n) (Fin n) ℂ, Qᴴ * Q = 1 ∧
      ∀ i j, e j < e i → (Q * g.val) i j = 0 := by
  let f : Fin n → EuclideanSpace ℂ (Fin n) :=
    fun k => WithLp.toLp 2 (g.val.transpose (e.symm k))
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis hd f
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i => b (e i)
  have hv : Orthonormal ℂ v := b.orthonormal.comp e e.injective
  refine ⟨(frameMatrix v)ᴴ,?_,?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (frameMatrix_gram v hv)
  · intro i j hij
    rw [← inner_matrix_col_col]
    have hcol : WithLp.toLp 2 ((frameMatrix v).transpose i) = v i := by
      apply WithLp.ofLp_injective
      rfl
    rw [hcol]
    have h : inner ℂ (v i) (f (e j)) = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular hd f hij
    have hj : f (e j) = WithLp.toLp 2 (g.val.transpose j) := by
      simp only [f, e.symm_apply_apply]
    rwa [hj] at h

end BLMMRPrimitive.Flags
end
