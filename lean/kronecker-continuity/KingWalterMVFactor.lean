import KingWalterDualGlue

/-! The other half of dual Mayer–Vietoris. A functional vanishing
on both members factors through the connecting homomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

abbrev mvBoundary (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V) (n : ℕ) :
    Homology X (n+1) →ₗ[ℚ] Homology (TopCat.of (U ∩ V : Set X)) n :=
  (singularMayerVietorisConnectingMap rationalCoefficients X U V ho hv hc n).hom

variable (X : TopCat.{0}) (U V : Set X)
  (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)

theorem factor_connecting (n : ℕ) (a : Dual ℚ (Homology X (n+1)))
    (h : ∀ x, a (inducedQ (inclusionQ X U) (n+1) x) = 0)
    (k : ∀ y, a (inducedQ (inclusionQ X V) (n+1) y) = 0) :
    ∃ b : Dual ℚ (Homology (TopCat.of (U ∩ V : Set X)) n), ∀ z,
      b (mvBoundary X U V ho hv hc n z) = a z := by
  let S : (Homology (TopCat.of U) (n+1) × Homology (TopCat.of V) (n+1)) →ₗ[ℚ] Homology X (n+1) :=
    singularMayerVietorisSumMap rationalCoefficients X U V (n+1)
  have hex : Function.Exact S (mvBoundary X U V ho hv hc n) :=
    singularMayerVietoris_exact_connecting rationalCoefficients X U V ho hv hc n
  apply factor_dual
  intro z hz
  obtain ⟨⟨x,y⟩,rfl⟩ := (hex z).mp hz
  change a (inducedQ (inclusionQ X U) (n+1) x + inducedQ (inclusionQ X V) (n+1) y) = 0
  rw [map_add,h,k,zero_add]

theorem boundary_range (n : ℕ) (z : Homology (TopCat.of (U ∩ V : Set X)) n) :
    (∃ w, mvBoundary X U V ho hv hc n w = z) ↔
      inducedQ (overlapLeft X U V) n z = 0 ∧ inducedQ (overlapRight X U V) n z = 0 := by
  let D : Homology (TopCat.of (U ∩ V : Set X)) n →ₗ[ℚ]
      (Homology (TopCat.of U) n × Homology (TopCat.of V) n) :=
    singularMayerVietorisDifferenceMap rationalCoefficients X U V n
  have hex : Function.Exact (mvBoundary X U V ho hv hc n) D :=
    singularMayerVietoris_exact_difference rationalCoefficients X U V ho hv hc n
  rw [← show D z = 0 ↔ ∃ w, mvBoundary X U V ho hv hc n w = z from hex z]
  change (inducedQ (overlapLeft X U V) n z,-inducedQ (overlapRight X U V) n z) = (0,0) ↔ _
  simp only [Prod.mk.injEq,neg_eq_zero]

end KingWalterExperiment
