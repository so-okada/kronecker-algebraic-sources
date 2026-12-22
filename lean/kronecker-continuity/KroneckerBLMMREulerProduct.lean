import KingWalterMayerVietoris

/-! Homotopy invariance of the ordinary rational Euler characteristic
and removal of a contractible factor from a product. -/

set_option autoImplicit false

namespace BLMMRPrimitive.Flags
open KingWalterExperiment KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped ContinuousMap

theorem heuler_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℤ} (e : X ≃ₕ Y) (h : HasEuler Y k) : HasEuler X k := by
  obtain ⟨hy, rfl⟩ := h
  refine ⟨admissible_of_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e hy, ?_⟩
  unfold ordinaryEuler
  congr 1
  funext n
  rw [betti_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e n]

theorem heuler_prod_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    {F : Type} [TopologicalSpace F] {k : ℤ} (h : HasEuler F k) :
    HasEuler (X × F) k := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact heuler_homotopy ((e.prodCongr (ContinuousMap.HomotopyEquiv.refl F)).trans
    (Homeomorph.uniqueProd Unit F).toHomotopyEquiv) h

end BLMMRPrimitive.Flags
