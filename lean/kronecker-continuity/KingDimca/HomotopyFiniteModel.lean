import FiniteSimplicialHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Equiv

/-!
Transport actual rational singular homology along a topological homotopy
equivalence. This supports finite homotopy models for noncompact quotients.
The simplicial-to-singular comparison for geometric realization is an explicit
hypothesis of the final theorem, not an axiom or an asserted existence result.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open CategoryTheory AlgebraicTopology
open KroneckerOrdinarySingularEuler

def homotopyHomologyIso {X Y : TopCat.{0}}
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : Homology X n ≅ Homology Y n := by
  let H := (singularHomologyFunctor (ModuleCat ℚ) n).obj rationalCoefficients
  let f : X ⟶ Y := TopCat.ofHom e.toFun
  let g : Y ⟶ X := TopCat.ofHom e.invFun
  let hl : TopCat.Homotopy (f ≫ g) (𝟙 X) := Classical.choice e.left_inv
  let hr : TopCat.Homotopy (g ≫ f) (𝟙 Y) := Classical.choice e.right_inv
  refine { hom := H.map f, inv := H.map g, hom_inv_id := ?_, inv_hom_id := ?_ }
  · rw [← H.map_comp]
    have h : H.map (f ≫ g) = H.map (𝟙 X) :=
      hl.congr_homologyMap_singularChainComplexFunctor rationalCoefficients n
    rw [h, H.map_id]
  · rw [← H.map_comp]
    have h : H.map (g ≫ f) = H.map (𝟙 Y) :=
      hr.congr_homologyMap_singularChainComplexFunctor rationalCoefficients n
    rw [h, H.map_id]

theorem betti_homotopyEquiv {X Y : TopCat.{0}}
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : betti X n = betti Y n :=
  (homotopyHomologyIso e n).toLinearEquiv.finrank_eq

theorem admissible_of_homotopyEquiv {X Y : TopCat.{0}}
    (e : ContinuousMap.HomotopyEquiv X Y) (hY : Admissible Y) : Admissible X := by
  constructor
  · intro n
    let := hY.1 n
    let h := (homotopyHomologyIso e n).toLinearEquiv
    exact FiniteDimensional.of_injective h.toLinearMap h.injective
  · have hb : betti X = betti Y := funext (betti_homotopyEquiv e)
    rw [hb]
    exact hY.2

/-- A finite simplicial homotopy model suffices once the adjunction-unit map
has been proved to be a rational quasi-isomorphism. -/
theorem admissible_of_finite_realization_homotopy (X : TopCat.{0})
    (K : SSet.{0}) [K.Finite]
    (e : ContinuousMap.HomotopyEquiv X (SSet.toTop.obj K))
    [QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app K) rationalCoefficients)] :
    Admissible X :=
  admissible_of_homotopyEquiv e
    (admissible_of_finite_simplicial_comparison (SSet.toTop.obj K) K (sSetTopAdj.unit.app K))

/-- The exact production realization type, conditional on the two geometric
constructions named in the arguments. No King--Dimca input is used. -/
def realizationOfFiniteHomotopyModel (D : KroneckerPublishedModuli.Datum)
    (K : SSet.{0}) [K.Finite]
    (e : ContinuousMap.HomotopyEquiv (KroneckerPublishedModuli.canonical D) (SSet.toTop.obj K))
    [QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app K) rationalCoefficients)] :
    KroneckerScopedRealization.Realization D where
  space := KroneckerPublishedModuli.canonical D
  presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  admissible := admissible_of_finite_realization_homotopy _ K e

end KingDimcaExperiment

#print axioms KingDimcaExperiment.admissible_of_homotopyEquiv
#print axioms KingDimcaExperiment.realizationOfFiniteHomotopyModel
