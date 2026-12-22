import KingWalterMVVariation

/-! Localize a difference of two maps into a third space. The
local maps into the two target opens agree on the source overlap. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {X Y Z : TopCat.{0}} {U V : Set X} {S T : Set Y}
  (f g : X ⟶ Z) (m : Y ⟶ Z)
  (a : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of (S ∩ T : Set Y))
  (b : TopCat.of U ⟶ TopCat.of S) (c : TopCat.of U ⟶ TopCat.of T)
  (hl : a ≫ overlapLeft Y S T = overlapLeft X U V ≫ b)
  (hr : a ≫ overlapRight Y S T = overlapLeft X U V ≫ c)
  (hf : inclusionQ X U ≫ f = b ≫ inclusionQ Y S ≫ m)
  (hg : inclusionQ X U ≫ g = c ≫ inclusionQ Y T ≫ m)
  (hv : inclusionQ X V ≫ f = inclusionQ X V ≫ g)

include hl hr hf hg hv in
theorem variation_chains :
    ∃ φ : subspaceSmallShortComplex X U V rationalCoefficients ⟶
        subspaceSmallShortComplex Y S T rationalCoefficients,
      φ.τ₁ = chainsQ.map a ∧
      φ.τ₃ ≫ smallChainMap Y (twoSetFamily Y S T) rationalCoefficients ≫ chainsQ.map m =
        smallChainMap X (twoSetFamily X U V) rationalCoefficients ≫ (chainsQ.map f - chainsQ.map g) := by
  apply variation_pushout (subspaceSmallChainSquare X U V rationalCoefficients)
    (subspaceSmallChainSquare Y S T rationalCoefficients)
    (chainsQ.map a) (chainsQ.map b) (chainsQ.map c)
  · change chainsQ.map a ≫ chainsQ.map (overlapLeft Y S T) =
      chainsQ.map (overlapLeft X U V) ≫ chainsQ.map b
    rw [← Functor.map_comp,← Functor.map_comp,hl]
  · change chainsQ.map a ≫ chainsQ.map (overlapRight Y S T) =
      chainsQ.map (overlapLeft X U V) ≫ chainsQ.map c
    rw [← Functor.map_comp,← Functor.map_comp,hr]
  · rw [← Category.assoc,chains_first,← Category.assoc _ (smallChainMap Y (twoSetFamily Y S T) rationalCoefficients) (chainsQ.map m),
      chains_first,← Category.assoc _ (smallChainMap Y (twoSetFamily Y S T) rationalCoefficients) (chainsQ.map m),chains_second]
    change chainsQ.map (inclusionQ X U) ≫ (chainsQ.map f - chainsQ.map g) =
      (chainsQ.map b ≫ chainsQ.map (inclusionQ Y S) ≫ chainsQ.map m) -
        (chainsQ.map c ≫ chainsQ.map (inclusionQ Y T) ≫ chainsQ.map m)
    rw [Preadditive.comp_sub,← Functor.map_comp,← Functor.map_comp,hf,hg]
    simp only [Functor.map_comp]
  · rw [← Category.assoc,chains_second]
    change chainsQ.map (inclusionQ X V) ≫ (chainsQ.map f - chainsQ.map g) = 0
    rw [Preadditive.comp_sub,← Functor.map_comp,← Functor.map_comp,hv,sub_self]

end KingWalterExperiment
