import KingWalterSlant

/-! Fiber evaluation and normalization of integration against a cycle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

variable (X : TopCat.{0}) (n : ℕ) (u : ((ratChains X).sc n).cycles)

theorem cycle_closed : ((ratChains X).sc n).g (((ratChains X).sc n).iCycles u) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((ratChains X).sc n).iCycles_g) u

abbrev integrateCycle (A : TopCat.{0}) :=
  slantCycle X n (((ratChains X).sc n).iCycles u) (cycle_closed X n u) A

theorem integrate_vertex (A : TopCat.{0}) (a : TotalDual (TopCat.of (A × X)))
    (σ : simplicesQ A 0) :
    vertexEval (integrateCycle X n u A a) σ =
      pullDual (atFiber A X (prismVertex A σ)) a n (((ratChains X).sc n).homologyπ u) := by
  obtain ⟨c,hc⟩ := singular_cochain_exists _ a
  let z := ((ratChains X).sc n).iCycles u
  have hz := cycle_closed X n u
  rw [vertexEval_represents (slant_represents X n z hz A hc)]
  change c n (fixedCycleProductChosen X n z hz A 0 (generatorQ A σ (1 : ℚ))) = _
  rw [product_on_vertex]
  exact pull_represents (atFiber A X (prismVertex A σ)) hc n u

theorem integrate_unit (A : TopCat.{0}) (a : TotalDual (TopCat.of (A × X)))
    (hd : ∀ i, i ≠ n → a i = 0)
    (hf : ∀ p : A, pullDual (atFiber A X p) a n (((ratChains X).sc n).homologyπ u) = 1) :
    integrateCycle X n u A a = singularUnit A := by
  apply eq_unit_of_vertices
  · intro k hk
    exact slant_degree X n _ (cycle_closed X n u) A a k (hd _ (by omega))
  · intro σ
    rw [integrate_vertex,hf]

end KingWalterExperiment
