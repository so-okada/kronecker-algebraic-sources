import KingWalterModelCochain

/-! A linear functional on each standard simplex over A extends to a
natural operator on total singular cochains of spaces over A. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

abbrev CochainFamily (A : TopCat.{0}) :=
  ∀ (B : TopCat.{0}), (B ⟶ A) → AllCochains B →ₗ[ℚ] AllCochains B

def overNatural {A : TopCat.{0}} (T : CochainFamily A) : Prop :=
  ∀ (B C : TopCat.{0}) (f : B ⟶ A) (g : C ⟶ B) (c : AllCochains B),
    pullC g (T B f c) = T C (g ≫ f) (pullC g c)

abbrev ModelForms (A : TopCat.{0}) :=
  ∀ k : ℕ, (simplexFactor k ⟶ A) → Dual ℚ (AllCochains (simplexFactor k))

def modelId (k : ℕ) : simplicesQ (simplexFactor k) k :=
  ((simplexFactor k).toSSetObjEquiv _).symm (ContinuousMap.id _)

def simplexArrow {B : TopCat.{0}} {k : ℕ} (σ : simplicesQ B k) : simplexFactor k ⟶ B :=
  TopCat.ofHom (B.toSSetObjEquiv _ σ)

theorem model_eval {B : TopCat.{0}} {k : ℕ} (σ : simplicesQ B k) (c : AllCochains B) :
    simplexValue (simplexFactor k) (pullC (simplexArrow σ) c) (modelId k) =
      simplexValue B c σ := by
  change simplexValue _ (cochainPull (simplexArrow σ) c) (modelId k) = _
  rw [simplex_pull]
  rfl

variable {A : TopCat.{0}} (L : ModelForms A)

def modelAction (B : TopCat.{0}) (f : B ⟶ A) (c : AllCochains B) : AllCochains B :=
  fun k => (Sigma.desc (fun σ : simplicesQ B k =>
    ModuleCat.ofHom (L k (simplexArrow σ ≫ f) (pullC (simplexArrow σ) c) •
      LinearMap.id : ℚ →ₗ[ℚ] ℚ)) : (ratChains B).X k ⟶ rationalCoefficients).hom

theorem modelAction_value (B : TopCat.{0}) (f : B ⟶ A) (c : AllCochains B)
    {k : ℕ} (σ : simplicesQ B k) :
    simplexValue B (modelAction L B f c) σ =
      L k (simplexArrow σ ≫ f) (pullC (simplexArrow σ) c) := by
  let m : (ratChains B).X k ⟶ rationalCoefficients := ModuleCat.ofHom (modelAction L B f c k)
  have h : generatorQ B σ ≫ m = ModuleCat.ofHom
      (L k (simplexArrow σ ≫ f) (pullC (simplexArrow σ) c) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) := by
    change generatorQ B σ ≫ (Sigma.desc (fun τ : simplicesQ B k =>
      ModuleCat.ofHom (L k (simplexArrow τ ≫ f) (pullC (simplexArrow τ) c) •
        LinearMap.id : ℚ →ₗ[ℚ] ℚ)) : (ratChains B).X k ⟶ rationalCoefficients) = _
    unfold generatorQ SSet.ιChainComplex
    rw [Sigma.ι_comp_desc]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ℚ)).trans (mul_one _)

def extendModels : CochainFamily A := fun B f =>
  { toFun := modelAction L B f
    map_add' := by
      intro c d
      apply simplex_extQ
      intro k σ
      change simplexValue B (modelAction L B f (c+d)) σ =
        simplexValue B (modelAction L B f c) σ + simplexValue B (modelAction L B f d) σ
      rw [modelAction_value,modelAction_value,modelAction_value,map_add,map_add]
    map_smul' := by
      intro r c
      apply simplex_extQ
      intro k σ
      change simplexValue B (modelAction L B f (r • c)) σ =
        r • simplexValue B (modelAction L B f c) σ
      rw [modelAction_value,modelAction_value,map_smul,map_smul] }

theorem extendModels_natural : overNatural (extendModels L) := by
  intro B C f g c
  apply simplex_extQ
  intro k σ
  change simplexValue C (cochainPull g (modelAction L B f c)) σ =
    simplexValue C (modelAction L C (g ≫ f) (pullC g c)) σ
  rw [simplex_pull,modelAction_value,modelAction_value,pullC_comp]
  rfl

end KingWalterExperiment
