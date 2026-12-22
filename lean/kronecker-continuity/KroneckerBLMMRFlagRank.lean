import Mathlib

/-!
# A rank inequality at one filtration step

Restrict f to P. Its kernel embeds into ker f ⊓ P and its range is
contained in range f ⊓ Q. No strictness of the filtration is assumed.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem filtered_rank {V W : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (P : Submodule ℂ V) (Q : Submodule ℂ W)
    (h : ∀ x ∈ P, f x ∈ Q) :
    Module.finrank ℂ P ≤
      Module.finrank ℂ (LinearMap.ker f ⊓ P : Submodule ℂ V) +
      Module.finrank ℂ (LinearMap.range f ⊓ Q : Submodule ℂ W) := by
  let g : P →ₗ[ℂ] W := f.comp P.subtype
  have hr : LinearMap.range g ≤ LinearMap.range f ⊓ Q := by
    rintro y ⟨x, rfl⟩
    exact ⟨⟨x.val, rfl⟩, h x.val x.property⟩
  let i : LinearMap.ker g →ₗ[ℂ] (LinearMap.ker f ⊓ P : Submodule ℂ V) :=
    { toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective i := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (LinearMap.ker f ⊓ P : Submodule ℂ V) => z.val) e
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have hq := Submodule.finrank_mono hr
  have he := g.finrank_range_add_finrank_ker
  omega

end BLMMRPrimitive.Flags
