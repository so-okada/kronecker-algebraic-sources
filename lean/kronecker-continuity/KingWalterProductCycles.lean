import KingWalterProductZero

/-! The chosen fixed-cycle product preserves cycles and boundaries.
These are the two representative-level facts needed for descent to homology. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

def fixedCycleProductChosen (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0) :
    ∀ (A : TopCat.{0}) (k : ℕ),
      (ratChains A).X k ⟶ (ratChains (TopCat.of (A × X))).X (n+k) :=
  Classical.choose (fixed_cycle_product_zero_cycles X n z hz)

theorem fixedCycleProductChosen_zero (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)
    (A : TopCat.{0}) :
    fixedCycleProductChosen X n z hz A 0 =
      prismProduct X A 0 n (fixedCycleLift X 0 n 0 z) :=
  (Classical.choose_spec (fixed_cycle_product_zero_cycles X n z hz)).1 A

theorem fixedCycleProductChosen_boundary (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)
    (A : TopCat.{0}) (k : ℕ) :
    fixedCycleProductChosen X n z hz A (k+1) ≫
        (ratChains (TopCat.of (A × X))).d (n+k+1) (n+k) =
      (ratChains A).d (k+1) k ≫ fixedCycleProductChosen X n z hz A k :=
  (Classical.choose_spec (fixed_cycle_product_zero_cycles X n z hz)).2.1 A k

theorem fixedCycleProductChosen_natural (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)
    (A B : TopCat.{0}) (f : A ⟶ B) (k : ℕ) :
    (chainQ f).f k ≫ fixedCycleProductChosen X n z hz B k =
      fixedCycleProductChosen X n z hz A k ≫
        (chainQ ((appendSpace X).map f)).f (n+k) :=
  (Classical.choose_spec (fixed_cycle_product_zero_cycles X n z hz)).2.2.1 A B f k

theorem fixedCycleProductChosen_zero_cycle (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)
    (A : TopCat.{0}) :
    fixedCycleProductChosen X n z hz A 0 ≫
      ((ratChains (TopCat.of (A × X))).sc n).g = 0 :=
  (Classical.choose_spec (fixed_cycle_product_zero_cycles X n z hz)).2.2.2 A

theorem fixedCycleProductChosen_positive_cycle (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)
    (A : TopCat.{0}) (k : ℕ) (c : (ratChains A).X (k+1))
    (hc : (ratChains A).d (k+1) k c = 0) :
    (ratChains (TopCat.of (A × X))).d (n+k+1) (n+k)
      (fixedCycleProductChosen X n z hz A (k+1) c) = 0 := by
  have h := congrArg (fun f => f c)
    (fixedCycleProductChosen_boundary X n z hz A k)
  simpa only [ModuleCat.comp_apply,hc,map_zero] using h

theorem fixedCycleProductChosen_boundary_image (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)
    (A : TopCat.{0}) (k : ℕ) (b : (ratChains A).X (k+1)) :
    fixedCycleProductChosen X n z hz A k ((ratChains A).d (k+1) k b) =
      (ratChains (TopCat.of (A × X))).d (n+k+1) (n+k)
        (fixedCycleProductChosen X n z hz A (k+1) b) := by
  have h := congrArg (fun f => f b)
    (fixedCycleProductChosen_boundary X n z hz A k)
  simpa only [ModuleCat.comp_apply] using h.symm

end KingWalterExperiment
