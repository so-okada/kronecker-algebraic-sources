import KingWalterPrismProduct

/-! The degree-zero part of the prism product lands in cycles.
This is the bottom-degree condition not contained in the positive boundary
recursion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

theorem chainElement_zero {M : ModuleCat.{0} ℚ} :
    chainElement (0 : M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change (t : ℚ) • (0 : M) = 0
  simp

theorem prismProduct_zero_cycle (X Y : TopCat.{0}) (n : ℕ)
    (w : (prismChains X 0).X n)
    (hw : ((prismChains X 0).sc n).g w = 0) :
    prismProduct X Y 0 n w ≫
      ((ratChains (TopCat.of (Y × X))).sc n).g = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  change generatorQ Y σ ≫
      (prismProduct X Y 0 n w ≫
        ((ratChains (TopCat.of (Y × X))).sc n).g) =
    generatorQ Y σ ≫ 0
  have hw' :
      ((TopCat.toSSet.obj ((appendSpace X).obj (simplexFactor 0))).chainComplex
        rationalCoefficients).d n ((ComplexShape.down ℕ).next n) w = 0 := hw
  erw [comp_zero,← Category.assoc,prism_generator,Category.assoc,
    (prismMap X Y σ).comm,← Category.assoc,element_comp]
  change chainElement
      (((TopCat.toSSet.obj ((appendSpace X).obj (simplexFactor 0))).chainComplex
        rationalCoefficients).d n ((ComplexShape.down ℕ).next n) w) ≫
      (prismMap X Y σ).f ((ComplexShape.down ℕ).next n) = 0
  rw [hw',chainElement_zero,zero_comp]

theorem fixed_cycle_product_zero_cycles (X : TopCat.{0}) (n : ℕ)
    (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0) :
    ∃ P : ∀ (A : TopCat.{0}) (k : ℕ),
        (ratChains A).X k ⟶ (ratChains (TopCat.of (A × X))).X (n+k),
      (∀ A, P A 0 = prismProduct X A 0 n (fixedCycleLift X 0 n 0 z)) ∧
      (∀ A k, P A (k+1) ≫ (ratChains (TopCat.of (A × X))).d (n+k+1) (n+k) =
        (ratChains A).d (k+1) k ≫ P A k) ∧
      (∀ (A B : TopCat.{0}) (f : A ⟶ B) k, (chainQ f).f k ≫ P B k =
        P A k ≫ (chainQ ((appendSpace X).map f)).f (n+k)) ∧
      ∀ A, P A 0 ≫ ((ratChains (TopCat.of (A × X))).sc n).g = 0 := by
  obtain ⟨P,h₀,hb,hn⟩ := fixed_cycle_product X n z hz
  refine ⟨P,h₀,hb,hn,fun A => ?_⟩
  rw [h₀ A]
  exact prismProduct_zero_cycle X A n (fixedCycleLift X 0 n 0 z)
    (fixedCycleLift_cycle X 0 n 0 z hz)

end KingWalterExperiment
