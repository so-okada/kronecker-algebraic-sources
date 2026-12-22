import KingWalterMayerVietoris

/-! Evaluation of the Alexander–Whitney formula on unnormalized rational
singular chains. The shared vertex of the two faces has index i. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

def frontFace {n : ℕ} (i : Fin (n+1)) : ⦋i.val⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun j => ⟨j.val,by omega⟩
      monotone' := by intro a b h; exact Fin.le_def.mpr (Fin.le_def.mp h) }

def backFace {n : ℕ} (i : Fin (n+1)) : ⦋n-i.val⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun j => ⟨i.val + j.val,by omega⟩
      monotone' := by intro a b h; exact Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp h) _) }

variable (X : TopCat.{0})

abbrev simplicesQ (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

abbrev AllCochains := ∀ n : ℕ, Module.Dual ℚ (((TopCat.toSSet.obj X).chainComplex rationalCoefficients).X n)

def generatorQ {n : ℕ} (σ : simplicesQ X n) :=
  (TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficients) σ

def simplexValue (c : AllCochains X) {n : ℕ} (σ : simplicesQ X n) : ℚ :=
  c n (generatorQ X σ (1 : ℚ))

def faceValue (c d : AllCochains X) {n : ℕ} (σ : simplicesQ X n) : ℚ :=
  ∑ i : Fin (n+1), simplexValue X c ((TopCat.toSSet.obj X).map (frontFace i).op σ) *
    simplexValue X d ((TopCat.toSSet.obj X).map (backFace i).op σ)

def faceMorphism (c d : AllCochains X) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex rationalCoefficients).X n ⟶ rationalCoefficients :=
  Sigma.desc (fun σ : simplicesQ X n =>
    ModuleCat.ofHom (faceValue X c d σ • LinearMap.id : ℚ →ₗ[ℚ] ℚ))

def faceProduct (c d : AllCochains X) : AllCochains X :=
  fun n => (faceMorphism X c d n).hom

theorem generator_faceProduct (c d : AllCochains X) (n : ℕ) (σ : simplicesQ X n) :
    generatorQ X σ ≫ faceMorphism X c d n =
      ModuleCat.ofHom (faceValue X c d σ • LinearMap.id : ℚ →ₗ[ℚ] ℚ) := by
  unfold generatorQ SSet.ιChainComplex faceMorphism
  rw [Sigma.ι_comp_desc]

theorem simplex_faceProduct (c d : AllCochains X) (n : ℕ) (σ : simplicesQ X n) :
    simplexValue X (faceProduct X c d) σ = faceValue X c d σ := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (generator_faceProduct X c d n σ)) (1 : ℚ)
  change simplexValue X (faceProduct X c d) σ = faceValue X c d σ * 1 at h
  rwa [mul_one] at h

end KingWalterExperiment
