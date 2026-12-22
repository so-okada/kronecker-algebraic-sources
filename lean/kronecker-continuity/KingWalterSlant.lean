import KingWalterProductHomology
import KingWalterVertexEvaluation

/-! Integration against a fixed cycle in the second factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

variable (X : TopCat.{0}) (n : ℕ) (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)

def slantCycle (A : TopCat.{0}) (a : TotalDual (TopCat.of (A × X))) : TotalDual A :=
  fun k => (a (n+k)).comp (productHomology X n z hz A k)

def slantCochain (A : TopCat.{0}) (c : AllCochains (TopCat.of (A × X))) : AllCochains A :=
  fun k => (c (n+k)).comp (fixedCycleProductChosen X n z hz A k).hom

theorem slant_represents (A : TopCat.{0}) {a : TotalDual (TopCat.of (A × X))}
    {c : AllCochains (TopCat.of (A × X))} (hc : RepresentsAll _ c a) :
    RepresentsAll A (slantCochain X n z hz A c) (slantCycle X n z hz A a) := by
  intro k x
  obtain ⟨y,hy,he⟩ := productHomology_representative X n z hz A k x
  have h := hc (n+k) y
  rw [hy,he] at h
  exact h

theorem slant_natural {A B : TopCat.{0}} (f : A ⟶ B) (a : TotalDual (TopCat.of (B × X))) :
    slantCycle X n z hz A (pullDual ((appendSpace X).map f) a) =
      pullDual f (slantCycle X n z hz B a) := by
  funext k
  apply LinearMap.ext
  intro x
  exact congrArg (a (n+k)) (productHomology_natural X n z hz f k x).symm

theorem slant_degree (A : TopCat.{0}) (a : TotalDual (TopCat.of (A × X))) (k : ℕ)
    (h : a (n+k) = 0) : slantCycle X n z hz A a k = 0 := by
  unfold slantCycle
  rw [h]
  rfl

def prismVertex (A : TopCat.{0}) (σ : simplicesQ A 0) : A :=
  A.toSSetObjEquiv _ σ (simplexVertex 0 0)

theorem product_on_vertex (A : TopCat.{0}) (σ : simplicesQ A 0) :
    fixedCycleProductChosen X n z hz A 0 (generatorQ A σ (1 : ℚ)) =
      (chainQ (atFiber A X (prismVertex A σ))).f n z := by
  let w := fixedCycleLift X 0 n 0 z
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (prism_generator X A 0 n w σ)) (1 : ℚ)
  have hu : chainElement w (1 : ℚ) = w := one_smul ℚ w
  change prismProduct X A 0 n w (generatorQ A σ (1 : ℚ)) =
    (prismMap X A σ).f n (chainElement w (1 : ℚ)) at he
  rw [hu] at he
  rw [fixedCycleProductChosen_zero]
  refine he.trans ?_
  let G := (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  let i := atFiber (simplexFactor 0) X (simplexVertex 0 0)
  let j := (appendSpace X).map (TopCat.ofHom (A.toSSetObjEquiv _ σ))
  have h : G.map i ≫ G.map j = G.map (atFiber A X (prismVertex A σ)) :=
    (G.map_comp i j).symm
  exact DFunLike.congr_fun (congrArg (fun f => (f.f n).hom) h) z

end KingWalterExperiment
