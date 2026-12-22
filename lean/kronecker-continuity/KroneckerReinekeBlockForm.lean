import KroneckerReinekeCoordinates
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A square linear combination of Kronecker products transforms by
the required positive power of the two-vertex determinant character.

This step enters the separation of stable Kronecker orbits in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Block
open Reineke.Coordinates KroneckerAllMPublishedDatum KroneckerRingQuiverFamilies
open KroneckerPublishedIndivisibility KroneckerKingCharacter Matrix
open scoped Kronecker

variable {m a b n l : ℕ} {I : Type}

abbrev Out (b l : ℕ) := Fin b × Fin l
abbrev Coeff (m l : ℕ) (I : Type) := Fin l → I → Fin m → ℂ
abbrev Change (m a b : ℕ) := Gauge (datum m a b).dimension ℂ

def sourceInv (g : Change m a b) : Matrix (Fin a) (Fin a) ℂ :=
  ((g (0 : Fin 2))⁻¹).val

def sink (g : Change m a b) : Matrix (Fin b) (Fin b) ℂ := (g (1 : Fin 2)).val

def arrow (M : Ambient (datum m a b)) (j : Fin m) : Matrix (Fin b) (Fin a) ℂ := M j

def block (w : Coeff m l I) (M : Ambient (datum m a b)) :
    Matrix (Out b l) (Fin a × I) ℂ :=
  ∑ j : Fin m, arrow M j ⊗ₖ (Matrix.of fun i k => w i k j)

def square (e : Out b l ≃ Fin a × I) (w : Coeff m l I) (M : Ambient (datum m a b)) :=
  (block w M).submatrix id e

theorem entry (w : Coeff m l I) (M : Ambient (datum m a b))
    (i : Out b l) (k : Fin a × I) :
    block w M i k = ∑ j : Fin m, arrow M j i.1 k.1 * w i.2 k.2 j := by
  rw [block, Matrix.sum_apply]
  rfl

def polynomial (e : Out b l ≃ Fin a × I) (w : Coeff m l I) :
    MvPolynomial (Entry (datum m a b)) ℂ :=
  Matrix.det (Matrix.of fun i k : Out b l =>
    ∑ j : Fin m, MvPolynomial.X (σ := Entry (datum m a b)) ⟨j,i.1,(e k).1⟩ *
      MvPolynomial.C (w i.2 (e k).2 j))

theorem value_det (e : Out b l ≃ Fin a × I) (w : Coeff m l I) (M : Ambient (datum m a b)) :
    value (D := datum m a b) (polynomial e w) M = (square e w M).det := by
  unfold value polynomial
  rw [RingHom.map_det]
  congr 1
  ext i k
  change _ = block w M i (e k)
  rw [entry]
  simp [RingHom.mapMatrix_apply, entries, arrow]

variable [Fintype I] [DecidableEq I]

theorem covariance (w : Coeff m l I) (M : Ambient (datum m a b)) (g : Change m a b) :
    block w (gauge (datum m a b).source (datum m a b).target (datum m a b).dimension g M) =
      (sink g ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) * block w M *
      (sourceInv g ⊗ₖ (1 : Matrix I I ℂ)) := by
  unfold block
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rfl

theorem det_square (e : Out b l ≃ Fin a × I) (w : Coeff m l I)
    (M : Ambient (datum m a b)) (g : Change m a b) :
    (square e w (gauge (datum m a b).source (datum m a b).target
        (datum m a b).dimension g M)).det =
      (sourceInv g).det ^ Fintype.card I * (sink g).det ^ l * (square e w M).det := by
  let L := sink g ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)
  let R := sourceInv g ⊗ₖ (1 : Matrix I I ℂ)
  have he : (L * block w M * R).submatrix id e =
      L * (square e w M) * (R.submatrix e e) := by
    rw [← submatrix_mul_equiv _ _ id e e, ← submatrix_mul_equiv L _ id (Equiv.refl _) e]
    rfl
  unfold square
  rw [covariance, he, det_mul, det_mul, det_submatrix_equiv_self]
  simp only [L, R, det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin, square]
  ring

theorem factor_eq (g : Change m a b) (n : ℕ) :
    (factor (D := datum m a b) g n : ℂ) =
      (sourceInv g).det ^ (n*b) * (sink g).det ^ (n*a) := by
  have hi : (sourceInv g).det =
      (↑((determinantUnit (datum m a b).dimension ℂ g (0 : Fin 2))⁻¹) : ℂ) := by
    unfold determinantUnit
    rw [← map_inv]
    rfl
  rw [hi]
  change (↑((∏ v : Fin 2, determinantUnit (datum m a b).dimension ℂ g v ^
    kingWeight (datum m a b) v) ^ n) : ℂ) = _
  rw [Fin.prod_univ_two, king_character_zero, king_character_one,
    _root_.zpow_neg, _root_.zpow_natCast, _root_.zpow_natCast, ← _root_.inv_pow,
    Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b, Nat.mul_comm a]
  rfl

def detForm (e : Out b (n*a) ≃ Fin a × I) (w : Coeff m (n*a) I)
    (hc : Fintype.card I = n*b) : Form (datum m a b) n where
  poly := polynomial e w
  law g M := by
    rw [value_det, value_det, det_square, hc, factor_eq]

end Reineke.Block
