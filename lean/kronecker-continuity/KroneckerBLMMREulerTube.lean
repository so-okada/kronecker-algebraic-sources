import KingWalterMayerVietoris
import KroneckerBLMMREulerProduct

/-!
# Euler characteristic from a tubular neighbourhood

The neighbourhood has the homotopy type of the changed locus. Its
intersection with the open complement contributes zero to Mayer–Vietoris.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment
open scoped ContinuousMap

structure Tube (X A W : Type) [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace W] where
  U : Set X
  V : Set X
  openU : IsOpen U
  openV : IsOpen V
  cover : U ∪ V = Set.univ
  retract : U ≃ₕ A
  outside : V ≃ₜ W
  overlap : HasEuler (U ∩ V : Set X) 0

theorem Tube.euler {X A W : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace W] {a w : ℤ} (t : Tube X A W) (ha : HasEuler A a)
    (hw : HasEuler W w) : HasEuler X (w + a) := by
  have h := union_euler t.openU t.openV (heuler_homotopy t.retract ha)
    (transfer_euler t.outside hw) t.overlap
  rw [t.cover, sub_zero, add_comm a w] at h
  exact transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph X).symm h

end BLMMRPrimitive.Flags
