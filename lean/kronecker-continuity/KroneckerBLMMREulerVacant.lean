import KroneckerBLMMREulerAdaptedConvex

/-!
# Empty intersections in a convex cover

The empty open subset of the zero-dimensional model has empty zero
section and empty complement. It works for arbitrary maps into the base.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem vacant_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hx : X → False) (hy : Y → False) : Nonempty (X ≃ₜ Y) :=
  ⟨{ toFun := fun x => (hx x).elim
     invFun := fun y => (hy y).elim
     left_inv := fun x => (hx x).elim
     right_inv := fun y => (hy y).elim
     continuous_toFun := continuous_iff_continuousAt.mpr (fun x => (hx x).elim)
     continuous_invFun := continuous_iff_continuousAt.mpr (fun y => (hy y).elim) }⟩

theorem ConvexPatch.empty {X A V : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace V] (a : A → X) (v : V → X) : ConvexPatch a v (∅ : Set X) := by
  refine ⟨0,0,∅,isOpen_empty,?_,?_,?_,?_⟩
  · intro p hp
    exact False.elim hp
  · apply vacant_equiv
    · exact fun x => x.property
    · exact fun y => y.property
  · apply vacant_equiv
    · exact fun x => x.property
    · exact fun y => y.property.1
  · apply vacant_equiv
    · exact fun x => x.property
    · exact fun y => y.property.1

end BLMMRPrimitive.Flags
