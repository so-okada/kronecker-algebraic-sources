import KingWalterStandardSimplex

/-! Fixed cycles on the second factor lift to every vertex of a standard
simplex. Differences of two vertex lifts bound with zero projection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open Convexity

def simplexVertex (k : ℕ) (i : Fin (k+1)) : simplexFactor k :=
  StdSimplex.single i

def fixedCycleLift (X : TopCat.{0}) (k n : ℕ) (i : Fin (k+1))
    (z : (ratChains X).X n) :
    (ratChains (TopCat.of (simplexFactor k × X))).X n :=
  (chainQ (atFiber (simplexFactor k) X (simplexVertex k i))).f n z

theorem fixedCycleLift_cycle (X : TopCat.{0}) (k n : ℕ) (i : Fin (k+1))
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0) :
    ((ratChains (TopCat.of (simplexFactor k × X))).sc n).g
      (fixedCycleLift X k n i z) = 0 := by
  let F := HomologicalComplex.shortComplexFunctor
    (ModuleCat ℚ) (ComplexShape.down ℕ) n
  let p := F.map (chainQ (atFiber (simplexFactor k) X (simplexVertex k i)))
  have h :
      ((ratChains (TopCat.of (simplexFactor k × X))).sc n).g (p.τ₂ z) =
        p.τ₃ (((ratChains X).sc n).g z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom p.comm₂₃) z
  change ((ratChains (TopCat.of (simplexFactor k × X))).sc n).g (p.τ₂ z) = 0
  rw [h,hz,map_zero]

theorem fixedCycleLift_projection (X : TopCat.{0}) (k n : ℕ) (i : Fin (k+1))
    (z : (ratChains X).X n) :
    (chainQ (productSecond (simplexFactor k) X)).f n
      (fixedCycleLift X k n i z) = z := by
  let G := (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  have h : G.map (atFiber (simplexFactor k) X (simplexVertex k i)) ≫
      G.map (productSecond (simplexFactor k) X) = 𝟙 (G.obj X) := by
    rw [← G.map_comp,show atFiber (simplexFactor k) X (simplexVertex k i) ≫
      productSecond (simplexFactor k) X = 𝟙 X from rfl,G.map_id]
  exact DFunLike.congr_fun
    (congrArg (fun f : G.obj X ⟶ G.obj X => (f.f n).hom) h) z

theorem simplex_edge_fill (X : TopCat.{0}) (k n : ℕ) (i j : Fin (k+1))
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0) :
    ∃ w : (ratChains (TopCat.of (simplexFactor k × X))).X (n+1),
      (ratChains (TopCat.of (simplexFactor k × X))).d (n+1) n w =
        fixedCycleLift X k n j z - fixedCycleLift X k n i z ∧
      (chainQ (productSecond (simplexFactor k) X)).f (n+1) w = 0 := by
  let : ContractibleSpace (simplexFactor k) := simplexFactor_contractible k
  apply endpoint_kernel_fill (simplexFactor k) X n
    (fixedCycleLift X k n i z) (fixedCycleLift X k n j z)
  · exact fixedCycleLift_cycle X k n i z hz
  · exact fixedCycleLift_cycle X k n j z hz
  · rw [fixedCycleLift_projection,fixedCycleLift_projection]

end KingWalterExperiment
