import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Numerical minors and strict log-convexity for the displayed data of Example 8.3. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace KroneckerAlgebraic.Examples

/-- Example 8.3: the four displayed leading principal determinants. -/
theorem hankel_leading :
    Matrix.det (!![33] : Matrix (Fin 1) (Fin 1) ℤ) = 33 ∧
    Matrix.det (!![33,1712; 1712,141630] : Matrix (Fin 2) (Fin 2) ℤ) = 1742846 ∧
    Matrix.det (!![33,1712,141630; 1712,141630,14591502; 141630,14591502,1711451612] : Matrix (Fin 3) (Fin 3) ℤ) = 191757979454860 ∧
    Matrix.det (!![33,1712,141630,14591502; 1712,141630,14591502,1711451612; 141630,14591502,1711451612,218702781864; 14591502,1711451612,218702781864,29702342619483] : Matrix (Fin 4) (Fin 4) ℤ) = 47100294219268047658261620 := by
  have h₁ : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h₂ : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h₃ : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_zero, Matrix.submatrix,
    Fin.sum_univ_succ, h₁, h₂, h₃]

/-- Example 8.3. All 69 nonempty minors, in increasing row and column order.
This is a finite check of the displayed matrix, not the all-orders conjecture. -/
theorem hankel_minors :
    0 < Matrix.det (!![33] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![1712] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![141630] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![14591502] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![1712] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![141630] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![14591502] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![1711451612] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![141630] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![14591502] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![1711451612] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![218702781864] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![14591502] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![1711451612] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![218702781864] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![29702342619483] : Matrix (Fin 1) (Fin 1) ℤ) ∧
    0 < Matrix.det (!![33,1712; 1712,141630] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,141630; 1712,14591502] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,14591502; 1712,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,141630; 141630,14591502] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,14591502; 141630,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,14591502; 14591502,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,1712; 141630,14591502] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,141630; 141630,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,14591502; 141630,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,141630; 14591502,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,14591502; 14591502,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,14591502; 1711451612,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,1712; 14591502,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,141630; 14591502,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,14591502; 14591502,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,141630; 1711451612,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,14591502; 1711451612,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,14591502; 218702781864,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,141630; 141630,14591502] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,14591502; 141630,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,1711451612; 141630,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,14591502; 14591502,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,1711451612; 14591502,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![14591502,1711451612; 1711451612,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,141630; 14591502,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,14591502; 14591502,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1712,1711451612; 14591502,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,14591502; 1711451612,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,1711451612; 1711451612,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![14591502,1711451612; 218702781864,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,14591502; 14591502,1711451612] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,1711451612; 14591502,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![141630,218702781864; 14591502,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![14591502,1711451612; 1711451612,218702781864] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![14591502,218702781864; 1711451612,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![1711451612,218702781864; 218702781864,29702342619483] : Matrix (Fin 2) (Fin 2) ℤ) ∧
    0 < Matrix.det (!![33,1712,141630; 1712,141630,14591502; 141630,14591502,1711451612] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,1712,14591502; 1712,141630,1711451612; 141630,14591502,218702781864] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,141630,14591502; 1712,14591502,1711451612; 141630,1711451612,218702781864] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![1712,141630,14591502; 141630,14591502,1711451612; 14591502,1711451612,218702781864] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,1712,141630; 1712,141630,14591502; 14591502,1711451612,218702781864] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,1712,14591502; 1712,141630,1711451612; 14591502,1711451612,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,141630,14591502; 1712,14591502,1711451612; 14591502,218702781864,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![1712,141630,14591502; 141630,14591502,1711451612; 1711451612,218702781864,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,1712,141630; 141630,14591502,1711451612; 14591502,1711451612,218702781864] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,1712,14591502; 141630,14591502,218702781864; 14591502,1711451612,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,141630,14591502; 141630,1711451612,218702781864; 14591502,218702781864,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![1712,141630,14591502; 14591502,1711451612,218702781864; 1711451612,218702781864,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![1712,141630,14591502; 141630,14591502,1711451612; 14591502,1711451612,218702781864] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![1712,141630,1711451612; 141630,14591502,218702781864; 14591502,1711451612,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![1712,14591502,1711451612; 141630,1711451612,218702781864; 14591502,218702781864,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![141630,14591502,1711451612; 14591502,1711451612,218702781864; 1711451612,218702781864,29702342619483] : Matrix (Fin 3) (Fin 3) ℤ) ∧
    0 < Matrix.det (!![33,1712,141630,14591502; 1712,141630,14591502,1711451612; 141630,14591502,1711451612,218702781864; 14591502,1711451612,218702781864,29702342619483] : Matrix (Fin 4) (Fin 4) ℤ) := by
  have h₁ : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h₂ : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h₃ : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_zero, Matrix.submatrix,
    Fin.sum_univ_succ, h₁, h₂, h₃]

/-- Example 8.3. The five displayed strict log-convexity inequalities. -/
theorem hankel_log_convex :
    (1712 : ℤ) ^ 2 < 33 * 141630 ∧
    (141630 : ℤ) ^ 2 < 1712 * 14591502 ∧
    (14591502 : ℤ) ^ 2 < 141630 * 1711451612 ∧
    (1711451612 : ℤ) ^ 2 < 14591502 * 218702781864 ∧
    (218702781864 : ℤ) ^ 2 < 1711451612 * 29702342619483 := by norm_num

end KroneckerAlgebraic.Examples
