import KroneckerBLMMRFlagSplitModel
import KroneckerBLMMRFlagComplement

/-!
# Graphs of filtered maps in adapted coordinates

Projection onto the graph along the subobject preserves every flag step.
Subtracting the projection gives the complementary summand at that step.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
namespace Adapted

variable {R S T : Finset Label} {U : Spaces R} (d : Adapted R S T U)
variable (f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t)

def graph : Spaces R := fun t =>
  { carrier := {x | (d.e t x).2 = f t (d.e t x).1}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change (d.e t x).2 = f t (d.e t x).1 at hx
      change (d.e t y).2 = f t (d.e t y).1 at hy
      simp [hx, hy]
    smul_mem' := by
      intro a x hx
      change (d.e t x).2 = f t (d.e t x).1 at hx
      simp [hx] }

theorem mem_graph (t : Bool) (x : Fibre R t) :
    x ∈ d.graph f t ↔ (d.e t x).2 = f t (d.e t x).1 := Iff.rfl

theorem graph_complement
    (hf : ∀ t k x, x ∈ stepSpace S t k → f t x ∈ stepSpace T t k) :
    FilteredComplement U (d.graph f) := by
  let p (t : Bool) (x : Fibre R t) := (d.e t).symm ((d.e t x).1, f t (d.e t x).1)
  have ep (t : Bool) (x : Fibre R t) :
      d.e t (p t x) = ((d.e t x).1, f t (d.e t x).1) :=
    (d.e t).apply_symm_apply _
  have hg (t : Bool) (x : Fibre R t) : p t x ∈ d.graph f t := by
    rw [d.mem_graph, ep]
  have hu (t : Bool) (x : Fibre R t) : x - p t x ∈ U t := by
    rw [d.sub, map_sub, ep]
    simp
  refine ⟨?_, ?_, ?_⟩
  · funext t
    change U t ⊓ d.graph f t = (⊥ : Submodule ℂ (Fibre R t))
    apply bot_unique
    intro x hx
    have h1 := (d.sub t x).mp hx.1
    have h2 := (d.mem_graph f t x).mp hx.2
    rw [h1, map_zero] at h2
    change x = 0
    apply (d.e t).injective
    rw [map_zero]
    exact Prod.ext h1 h2
  · funext t
    change U t ⊔ d.graph f t = (⊤ : Submodule ℂ (Fibre R t))
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨x - p t x, hu t x, p t x, hg t x, sub_add_cancel _ _⟩
  · intro t k
    apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro x hx
    have hs := ((d.step t k x).mp hx).1
    have hp : p t x ∈ stepSpace R t k := by
      rw [d.step, ep]
      exact ⟨hs, hf t k _ hs⟩
    exact Submodule.mem_sup.mpr
      ⟨x - p t x, ⟨hu t x, (stepSpace R t k).sub_mem hx hp⟩,
        p t x, ⟨hg t x, hp⟩, sub_add_cancel _ _⟩

end Adapted
end BLMMRPrimitive.Flags
end
