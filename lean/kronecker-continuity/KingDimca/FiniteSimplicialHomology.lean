import KroneckerScopedCanonicalGeometry
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
Finite simplicial sets have finite-dimensional rational homology with finite
support. An explicit rational quasi-isomorphism from a finite simplicial set
to the singular simplicial set of a space produces the repository's exact
finite-chain model and admissibility predicate.

No existence of a triangulation or of such a comparison is assumed globally.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open KroneckerOrdinarySingularEuler KroneckerFiniteChainHomology

abbrev rationalCoefficients : ModuleCat ℚ := ModuleCat.of ℚ ℚ

/-- Normalized chains are the free rational module on nondegenerate simplices. -/
def normalizedChainsIso (K : SSet.{0}) (n : ℕ) :
    (K.normalizedChainComplex rationalCoefficients).X n ≅
      ModuleCat.of ℚ (K.nonDegenerate n →₀ ℚ) :=
  (K.isColimitCofanNormalizedChainComplex rationalCoefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (K.nonDegenerate n))

theorem normalizedChains_finite (K : SSet.{0}) [K.Finite] (n : ℕ) :
    FiniteDimensional ℚ ((K.normalizedChainComplex rationalCoefficients).X n) := by
  let e := (normalizedChainsIso K n).toLinearEquiv
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

theorem simplicialHomology_finite (K : SSet.{0}) [K.Finite] (n : ℕ) :
    FiniteDimensional ℚ (K.homology (C := ModuleCat ℚ) rationalCoefficients n) := by
  let := normalizedChains_finite K n
  let := chain_homology_finite (K.normalizedChainComplex rationalCoefficients) n
  let e := (K.homotopyEquivNormalizedChainComplex rationalCoefficients).toHomologyIso n
  exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective

theorem simplicialHomology_zero_above (K : SSet.{0}) [K.Finite] :
    ∃ b : ℕ, ∀ n, b ≤ n →
      Subsingleton (K.homology (C := ModuleCat ℚ) rationalCoefficients n) := by
  obtain ⟨b, hb⟩ := K.hasDimensionLT_of_finite
  let := hb
  exact ⟨b, fun n hn => ModuleCat.isZero_iff_subsingleton.mp
    (K.isZero_homology_of_hasDimensionLT rationalCoefficients n b hn)⟩

theorem simplicialHomology_finiteSupport (K : SSet.{0}) [K.Finite] :
    (Function.support (fun n => Module.finrank ℚ
      (K.homology (C := ModuleCat ℚ) rationalCoefficients n))).Finite := by
  obtain ⟨b, hb⟩ := simplicialHomology_zero_above K
  apply (Finset.finite_toSet (Finset.range b)).subset
  intro n hn
  apply Finset.mem_range.mpr
  by_contra h
  have hzero := hb n (Nat.le_of_not_gt h)
  let := hzero
  exact hn Module.finrank_zero_of_subsingleton

/-- The comparison hypothesis is explicit: `f` must induce a rational
quasi-isomorphism to the actual singular chain complex of `X`. -/
def finiteChainModelOfComparison (X : TopCat.{0}) (K : SSet.{0}) [K.Finite]
    (f : K ⟶ TopCat.toSSet.obj X)
    [QuasiIso (SSet.chainComplexMap f rationalCoefficients)] : Model X := by
  let b := Classical.choose K.hasDimensionLT_of_finite
  let : K.HasDimensionLT b := Classical.choose_spec K.hasDimensionLT_of_finite
  refine {
    chain := K.normalizedChainComplex rationalCoefficients
    finite := normalizedChains_finite K
    bound := b
    zero_above := fun n hn => ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_normalizedChainComplex_X_of_hasDimensionLT rationalCoefficients n b hn)
    comparison := fun n => ?_
  }
  exact (isoOfQuasiIsoAt (SSet.chainComplexMap f rationalCoefficients) n).symm ≪≫
    (K.homotopyEquivNormalizedChainComplex rationalCoefficients).toHomologyIso n

theorem admissible_of_finite_simplicial_comparison (X : TopCat.{0})
    (K : SSet.{0}) [K.Finite] (f : K ⟶ TopCat.toSSet.obj X)
    [QuasiIso (SSet.chainComplexMap f rationalCoefficients)] : Admissible X :=
  (finiteChainModelOfComparison X K f).admissible

end KingDimcaExperiment

#print axioms KingDimcaExperiment.simplicialHomology_finite
#print axioms KingDimcaExperiment.simplicialHomology_finiteSupport
#print axioms KingDimcaExperiment.admissible_of_finite_simplicial_comparison
