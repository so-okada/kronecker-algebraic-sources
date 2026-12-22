import KingWalterSimplexLift
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-! The two commuting differentials on singular chains of the product
of the cosimplicial simplex with a fixed space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open scoped Simplicial
open CategoryTheory.Preadditive

def appendSpace (X : TopCat.{0}) : TopCat.{0} ⥤ TopCat.{0} where
  obj A := TopCat.of (A × X)
  map f := TopCat.ofHom ⟨fun p => (f p.1,p.2),
    (f.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev prismFunctor (X : TopCat.{0}) :=
  SimplexCategory.toTop₀ ⋙ appendSpace X ⋙
    (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients

abbrev prismRow (X : TopCat.{0}) (n : ℕ) : CosimplicialObject (ModuleCat.{0} ℚ) :=
  prismFunctor X ⋙ HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n

abbrev prismChains (X : TopCat.{0}) (k : ℕ) :=
  ratChains (TopCat.of (simplexFactor k × X))

abbrev faceSum (X : TopCat.{0}) (k n : ℕ) :
    (prismChains X k).X n ⟶ (prismChains X (k+1)).X n :=
  AlternatingCofaceMapComplex.objD (prismRow X n) k

theorem coface_commutes {A B : CosimplicialObject (ModuleCat.{0} ℚ)}
    (f : A ⟶ B) (k : ℕ) :
    AlternatingCofaceMapComplex.objD A k ≫ f.app ⦋k+1⦌ =
      f.app ⦋k⦌ ≫ AlternatingCofaceMapComplex.objD B k := by
    simp only [AlternatingCofaceMapComplex.objD, sum_comp, comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_comp,comp_zsmul]
    congr 1
    apply f.naturality

theorem faceSum_boundary (X : TopCat.{0}) (k n m : ℕ) (z : (prismChains X k).X n) :
    (prismChains X (k+1)).d n m (faceSum X k n z) =
      faceSum X k m ((prismChains X k).d n m z) := by
  let f : prismRow X n ⟶ prismRow X m :=
    { app := fun i => ((prismFunctor X).obj i).d n m
      naturality := fun _ _ g => ((prismFunctor X).map g).comm n m }
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (coface_commutes f k)) z

theorem faceSum_twice (X : TopCat.{0}) (k n : ℕ) (z : (prismChains X k).X n) :
    faceSum X (k+1) n (faceSum X k n z) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (AlternatingCofaceMapComplex.d_squared (prismRow X n) k)) z

abbrev prismProjection (X : TopCat.{0}) (k n : ℕ) :=
  (chainQ (productSecond (simplexFactor k) X)).f n

theorem faceSum_projection (X : TopCat.{0}) (k n : ℕ) (z : (prismChains X k).X n)
    (hz : k = 0 ∨ prismProjection X k n z = 0) :
    prismProjection X (k+1) n (faceSum X k n z) = 0 := by
  let G := (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  let C : CosimplicialObject (ModuleCat.{0} ℚ) :=
    (Functor.const SimplexCategory).obj ((ratChains X).X n)
  let p : prismRow X n ⟶ C :=
    { app := fun i => (G.map (productSecond (SimplexCategory.toTop₀.obj i) X)).f n
      naturality := by
        intro i j g
        let a := (appendSpace X).map (SimplexCategory.toTop₀.map g)
        let b := productSecond (SimplexCategory.toTop₀.obj j) X
        have h : G.map a ≫ G.map b =
            G.map (productSecond (SimplexCategory.toTop₀.obj i) X) := by
          exact (G.map_comp a b).symm
        change (G.map a).f n ≫ (G.map b).f n =
          (G.map (productSecond (SimplexCategory.toTop₀.obj i) X)).f n ≫ 𝟙 _
        rw [Category.comp_id]
        exact congrArg (fun f => f.f n) h }
  have h : prismProjection X (k+1) n (faceSum X k n z) =
      AlternatingCofaceMapComplex.objD C k (prismProjection X k n z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (coface_commutes p k)) z
  rw [h]
  rcases hz with rfl | hz
  · have he : AlternatingCofaceMapComplex.objD C 0 = 0 := by
      simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two, CosimplicialObject.δ, C]
    rw [he]
    rfl
  · rw [hz,map_zero]

end KingWalterExperiment
