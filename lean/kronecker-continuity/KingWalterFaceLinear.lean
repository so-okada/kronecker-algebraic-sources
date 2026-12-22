import KingWalterFaceBoundary

/-! Bilinearity before passage to homology. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable (X : TopCat.{0})

theorem face_add_left (c e d : AllCochains X) :
    faceProduct X (c + e) d = faceProduct X c d + faceProduct X e d := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = simplexValue X (faceProduct X c d) σ + simplexValue X (faceProduct X e d) σ
  simp only [simplex_faceProduct, faceValue]
  simp [simplexValue, add_mul, Finset.sum_add_distrib]

theorem face_smul_left (r : ℚ) (c d : AllCochains X) :
    faceProduct X (r • c) d = r • faceProduct X c d := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = r * simplexValue X (faceProduct X c d) σ
  simp only [simplex_faceProduct, faceValue]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [simplexValue, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem face_sub_left (c e d : AllCochains X) :
    faceProduct X (c - e) d = faceProduct X c d - faceProduct X e d := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = simplexValue X (faceProduct X c d) σ - simplexValue X (faceProduct X e d) σ
  simp only [simplex_faceProduct, faceValue]
  simp [simplexValue, sub_mul, Finset.sum_sub_distrib]

theorem face_zero_left (d : AllCochains X) :
    faceProduct X 0 d = 0 := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = 0
  simp only [simplex_faceProduct, faceValue]
  simp [simplexValue]

theorem face_add_right (c e d : AllCochains X) :
    faceProduct X d (c + e) = faceProduct X d c + faceProduct X d e := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = simplexValue X (faceProduct X d c) σ + simplexValue X (faceProduct X d e) σ
  simp only [simplex_faceProduct, faceValue]
  simp [simplexValue, mul_add, Finset.sum_add_distrib]

theorem face_smul_right (r : ℚ) (c d : AllCochains X) :
    faceProduct X d (r • c) = r • faceProduct X d c := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = r * simplexValue X (faceProduct X d c) σ
  simp only [simplex_faceProduct, faceValue]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [simplexValue, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem face_sub_right (c e d : AllCochains X) :
    faceProduct X d (c - e) = faceProduct X d c - faceProduct X d e := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = simplexValue X (faceProduct X d c) σ - simplexValue X (faceProduct X d e) σ
  simp only [simplex_faceProduct, faceValue]
  simp [simplexValue, mul_sub, Finset.sum_sub_distrib]

theorem face_zero_right (d : AllCochains X) :
    faceProduct X d 0 = 0 := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = 0
  simp only [simplex_faceProduct, faceValue]
  simp [simplexValue]

end KingWalterExperiment
