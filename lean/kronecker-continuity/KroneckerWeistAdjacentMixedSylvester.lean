import KroneckerWeistAdjacentMixedProduct
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Expand the Sylvester determinant into its two pure column blocks and its
interior. This argument works over the nested power series ring itself. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open Polynomial

def liftPoly (a : Bal) (f : Polynomial Time) : Polynomial Bal :=
  C a * f.map PowerSeries.C

def column {R : Type} [CommRing R] {m : ℕ} (r : Fin m → ℕ) (f : Polynomial R)
    (i : Fin m) : R :=
  if r i ∈ Set.Icc i.val (i.val+m) then f.coeff (r i-i.val) else 0

theorem column_lift {m : ℕ} (r : Fin m → ℕ) (a : Bal) (f : Polynomial Time) :
    column r (liftPoly a f) = fun i => a*PowerSeries.C (column r f i) := by
  funext i
  simp only [column, liftPoly, coeff_C_mul, coeff_map]
  split <;> simp

theorem column_add {m : ℕ} (r : Fin m → ℕ) (f g : Polynomial Bal) :
    column r (f+g) = fun i => column r f i + column r g i := by
  funext i
  simp only [column, coeff_add]
  split <;> simp

abbrev Perm (m : ℕ) := Equiv.Perm (Fin (m+m))
def leftRows {m : ℕ} (σ : Perm m) (i : Fin m) := (σ (Fin.castAdd m i)).val
def rightRows {m : ℕ} (σ : Perm m) (i : Fin m) := (σ (Fin.natAdd m i)).val

theorem res_sum (m : ℕ) (f g : Polynomial Bal) :
    resultant f g m m =
    ∑ σ : Perm m, ((Equiv.Perm.sign σ : ℤ) : Bal) *
      ((∏ j, column (leftRows σ) g j)*(∏ j, column (rightRows σ) f j)) := by
  rw [resultant,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_add]
  simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, column, leftRows, rightRows]
  rfl

def interior (m : ℕ) (f₀ f₁ g₀ g₁ : Polynomial Bal) : Bal :=
  resultant (f₀+f₁) (g₀+g₁) m m -
  resultant (f₀+f₁) g₀ m m - resultant (f₀+f₁) g₁ m m -
  resultant f₀ (g₀+g₁) m m - resultant f₁ (g₀+g₁) m m +
  resultant f₀ g₀ m m + resultant f₀ g₁ m m +
  resultant f₁ g₀ m m + resultant f₁ g₁ m m

theorem interior_sum (m : ℕ) (f₀ f₁ g₀ g₁ : Polynomial Bal) :
    interior m f₀ f₁ g₀ g₁ =
    ∑ σ : Perm m, ((Equiv.Perm.sign σ : ℤ) : Bal) *
      (middle (column (rightRows σ) f₀) (column (rightRows σ) f₁) *
        middle (column (leftRows σ) g₀) (column (leftRows σ) g₁)) := by
  simp only [interior,res_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [column_add,middle]
  ring

theorem interior_cross (d : ℕ) (p : Bal) (a b c e : Polynomial Time) :
    Cross d p (interior (d+1) (liftPoly PowerSeries.X a) (liftPoly 1 b)
      (liftPoly (PowerSeries.X^d) c) (liftPoly p e)) := by
  rw [interior_sum]
  apply Cross.sum
  intro σ _
  simp only [column_lift]
  rw [← map_intCast (PowerSeries.C : Time →+* Bal)]
  exact (cross_middle d p (column (rightRows σ) a) (column (rightRows σ) b)
    (column (leftRows σ) c) (column (leftRows σ) e)).scale _

end WeistAdjacent
