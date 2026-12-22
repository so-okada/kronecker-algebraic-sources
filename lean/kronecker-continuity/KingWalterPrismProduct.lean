import KingWalterCoherentLift
import KingWalterFaceProduct

/-! The product with a fixed cycle on unnormalized rational singular chains.
We put the moving factor first, so the boundary formula has no extra sign. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits CategoryTheory.Preadditive Opposite Simplicial

def chainElement {M : ModuleCat.{0} ℚ} (w : M) : rationalCoefficients ⟶ M :=
  ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight w)

theorem element_comp {M N : ModuleCat.{0} ℚ} (w : M) (f : M ⟶ N) :
    chainElement w ≫ f = chainElement (f w) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact f.hom.map_smul (t : ℚ) w

variable (X Y : TopCat.{0})

abbrev prismMap {k : ℕ} (σ : simplicesQ Y k) :=
  chainQ ((appendSpace X).map (TopCat.ofHom (Y.toSSetObjEquiv _ σ)))

def prismProduct (k m : ℕ) (w : (prismChains X k).X m) :
    (ratChains Y).X k ⟶ (ratChains (TopCat.of (Y × X))).X m :=
  Sigma.desc (fun σ : simplicesQ Y k => chainElement w ≫ (prismMap X Y σ).f m)

theorem prism_generator (k m : ℕ) (w : (prismChains X k).X m) (σ : simplicesQ Y k) :
    generatorQ Y σ ≫ prismProduct X Y k m w = chainElement w ≫ (prismMap X Y σ).f m := by
  unfold generatorQ SSet.ιChainComplex prismProduct
  rw [Sigma.ι_comp_desc]
  rfl

theorem prism_face (k m : ℕ) (σ : simplicesQ Y (k+1)) (i : Fin (k+2)) :
    (prismRow X m).δ i ≫ (prismMap X Y σ).f m =
      (prismMap X Y ((TopCat.toSSet.obj Y).map (SimplexCategory.δ i).op σ)).f m := by
  let G := appendSpace X ⋙ (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  let s : simplexFactor (k+1) ⟶ Y := TopCat.ofHom (Y.toSSetObjEquiv _ σ)
  have h := G.map_comp (SimplexCategory.toTop₀.map (SimplexCategory.δ i)) s
  exact congrArg (fun f => f.f m) h.symm

theorem prism_boundary (k m : ℕ) (w : (prismChains X k).X m)
    (v : (prismChains X (k+1)).X (m+1))
    (hv : (prismChains X (k+1)).d (m+1) m v = faceSum X k m w) :
    prismProduct X Y (k+1) (m+1) v ≫ (ratChains (TopCat.of (Y × X))).d (m+1) m =
      (ratChains Y).d (k+1) k ≫ prismProduct X Y k m w := by
  apply SSet.chainComplex_hom_ext
  intro σ
  change generatorQ Y σ ≫ (prismProduct X Y (k+1) (m+1) v ≫
    (ratChains (TopCat.of (Y × X))).d (m+1) m) =
      generatorQ Y σ ≫ ((ratChains Y).d (k+1) k ≫ prismProduct X Y k m w)
  erw [← Category.assoc,prism_generator,Category.assoc,(prismMap X Y σ).comm,
    ← Category.assoc,element_comp,hv,← element_comp,Category.assoc,← Category.assoc
      (generatorQ Y σ)]
  have h := (TopCat.toSSet.obj Y).ιChainComplex_d (R := rationalCoefficients) σ
  unfold generatorQ ratChains
  rw [h]
  unfold faceSum AlternatingCofaceMapComplex.objD
  erw [sum_comp,comp_sum,sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [zsmul_comp,comp_zsmul,zsmul_comp,prism_face]
  congr 1
  exact (prism_generator X Y k m w _).symm

theorem prism_natural {Z : TopCat.{0}} (f : Y ⟶ Z) (k m : ℕ)
    (w : (prismChains X k).X m) :
    (chainQ f).f k ≫ prismProduct X Z k m w =
      prismProduct X Y k m w ≫ (chainQ ((appendSpace X).map f)).f m := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have h := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) rationalCoefficients σ
  change generatorQ Y σ ≫ (chainQ f).f k =
    generatorQ Z ((TopCat.toSSet.map f).app _ σ) at h
  erw [← Category.assoc,h,prism_generator,← Category.assoc,prism_generator,Category.assoc]
  let G := appendSpace X ⋙ (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  let s : simplexFactor k ⟶ Y := TopCat.ofHom (Y.toSSetObjEquiv _ σ)
  exact congrArg (fun t => chainElement w ≫ t.f m) (G.map_comp s f)

theorem fixed_cycle_product (n : ℕ) (z : (ratChains X).X n)
    (hz : ((ratChains X).sc n).g z = 0) :
    ∃ P : ∀ (A : TopCat.{0}) (k : ℕ),
        (ratChains A).X k ⟶ (ratChains (TopCat.of (A × X))).X (n+k),
      (∀ A, P A 0 = prismProduct X A 0 n (fixedCycleLift X 0 n 0 z)) ∧
      (∀ A k, P A (k+1) ≫ (ratChains (TopCat.of (A × X))).d (n+k+1) (n+k) =
        (ratChains A).d (k+1) k ≫ P A k) ∧
      ∀ (A B : TopCat.{0}) (f : A ⟶ B) k, (chainQ f).f k ≫ P B k =
        P A k ≫ (chainQ ((appendSpace X).map f)).f (n+k) := by
  obtain ⟨w,h₀,h⟩ := coherent_prisms X n z hz
  refine ⟨fun A k => prismProduct X A k (n+k) (w k),?_,?_,?_⟩
  · intro A
    exact congrArg (prismProduct X A 0 n) h₀
  · exact fun A k => prism_boundary X A k (n+k) _ _ (h k).1
  · exact fun A B f k => prism_natural X A f k (n+k) (w k)

end KingWalterExperiment
