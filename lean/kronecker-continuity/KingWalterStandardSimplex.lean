import KingWalterAlternatingFilling
import Mathlib.Analysis.Convex.Contractible

/-! The topological standard simplex is a contractible first factor.
This discharges the geometric hypothesis in the alternating filling step. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open Convexity
open scoped Simplicial

abbrev simplexFactor (k : ℕ) : TopCat.{0} :=
  SimplexCategory.toTop₀.obj ⦋k⦌

theorem simplexFactor_contractible (k : ℕ) :
    ContractibleSpace (simplexFactor k) := by
  change ContractibleSpace (StdSimplex ℝ (Fin (k+1)))
  let f : StdSimplex ℝ (Fin (k+1)) → (Fin (k+1) → ℝ) := fun t => t.weights
  have hs : Convex ℝ (Set.range f) := by
    dsimp [f]
    rw [StdSimplex.range_toFun_comp_weights]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq] at hx hy ⊢
    refine ⟨fun i => ?_,?_⟩
    · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp_rw [Pi.add_apply,Pi.smul_apply]
      rw [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,
        hx.2,hy.2,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab]
  have hne : (Set.range f).Nonempty := by
    let v : StdSimplex ℝ (Fin (k+1)) := StdSimplex.single 0
    exact ⟨f v,Set.mem_range_self v⟩
  let : ContractibleSpace (Set.range f) := hs.contractibleSpace hne
  exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).toHomeomorph.contractibleSpace

theorem simplex_alternating_fill (X : TopCat.{0}) (k n j : ℕ)
    (z : Fin (j+1) → (ratChains (TopCat.of (simplexFactor k × X))).X n)
    (hz : ∀ i, ((ratChains (TopCat.of (simplexFactor k × X))).sc n).g (z i) = 0)
    (hp : ∀ i, (chainQ (productSecond (simplexFactor k) X)).f n (z i) = 0) :
    ∃ w : (ratChains (TopCat.of (simplexFactor k × X))).X (n+1),
      (ratChains (TopCat.of (simplexFactor k × X))).d (n+1) n w =
        alternatingChain z ∧
      (chainQ (productSecond (simplexFactor k) X)).f (n+1) w = 0 := by
  let : ContractibleSpace (simplexFactor k) := simplexFactor_contractible k
  exact alternating_zero_projection_fill (simplexFactor k) X n j z hz hp

end KingWalterExperiment
