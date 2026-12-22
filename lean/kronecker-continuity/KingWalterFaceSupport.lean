import KingWalterFaceProduct
import KingWalterSmallSupport

/-! Both faces of a simplex supported in one member of a cover lie there. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable (X : TopCat.{0}) (U : Set X)

def supportedSimplices := smallSingularSimplices X (fun _ : Unit => U)

theorem simplexValue_zero (c : AllCochains X) (h : ∀ n, avoids X n (c n) U)
    {n : ℕ} (σ : simplicesQ X n) (hs : σ ∈ (supportedSimplices X U).obj (op ⦋n⦌)) :
    simplexValue X c σ = 0 := by
  let V := fun _ : Unit => U
  let τ : (smallSingularSimplices X V : SSet) _⦋n⦌ := ⟨σ,hs⟩
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_smallChainMap_f X V rationalCoefficients τ)) (1 : ℚ)
  have hh : generatorQ X σ (1 : ℚ) =
      (smallChainMap X V rationalCoefficients).f n
        ((smallSingularSimplices X V : SSet).ιChainComplex (R := rationalCoefficients) τ (1 : ℚ)) :=
    he.symm
  unfold simplexValue
  rw [hh]
  exact h n _

theorem faceProduct_avoids (c d : AllCochains X)
    (h : (∀ n, avoids X n (c n) U) ∨ (∀ n, avoids X n (d n) U)) (n : ℕ) :
    avoids X n (faceProduct X c d n) U := by
  let V := fun _ : Unit => U
  have he : (smallChainMap X V rationalCoefficients).f n ≫ faceMorphism X c d n = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    erw [← Category.assoc,ι_smallChainMap_f,comp_zero]
    change generatorQ X σ.val ≫ faceMorphism X c d n = 0
    have hz : faceValue X c d σ.val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases h with h | h
      · have hf := (supportedSimplices X U).map (frontFace i).op σ.property
        rw [simplexValue_zero X U c h ((TopCat.toSSet.obj X).map (frontFace i).op σ.val) hf,zero_mul]
      · have hf := (supportedSimplices X U).map (backFace i).op σ.property
        rw [simplexValue_zero X U d h ((TopCat.toSSet.obj X).map (backFace i).op σ.val) hf,mul_zero]
    rw [generator_faceProduct,hz,zero_smul]
    rfl
  intro x
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

end KingWalterExperiment
