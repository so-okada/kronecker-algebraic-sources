import KroneckerRWEulerOpen
import Mathlib.Topology.Homeomorph.Lemmas

/-! Additivity over a finite family of open components. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TorusLocalization.HasEuler
open Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {ι X : Type} [TopologicalSpace X] (f : X → ι)

def smallerFiber (i j : ι) (h : j ≠ i) :
    {x : {x : X // f x ≠ i} // f x.val = j} ≃ₜ {x : X // f x = j} where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val, x.property.symm ▸ h⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem fibers (z : ι → ℤ) (s : Finset ι) (hs : ∀ x, f x ∈ s)
    (ho : ∀ i, IsOpen {x | f x = i}) (hz : ∀ i ∈ s, HasEuler {x // f x = i} (z i)) :
    HasEuler X (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    let : IsEmpty X := ⟨fun x => Finset.notMem_empty (f x) (hs x)⟩
    rw [Finset.sum_empty]
    exact empty
  | @insert i s hi ih =>
    have hV : IsOpen {x | f x ≠ i} := by
      have he : {x | f x ≠ i} = ⋃ j, ⋃ (_ : j ≠ i), {x | f x = j} := by
        ext x
        simp
      rw [he]
      exact isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
    rw [Finset.sum_insert hi]
    refine two _ _ (ho i) hV (fun x => eq_or_ne (f x) i) (fun _ h k => k h)
      (hz i (Finset.mem_insert_self _ _)) ?_
    refine ih (fun x : {x // f x ≠ i} => f x.val) (fun x =>
      (Finset.mem_insert.mp (hs x.val)).resolve_left x.property)
      (fun j => (ho j).preimage continuous_subtypeVal) ?_
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact transfer (smallerFiber f i j hji) (hz j (Finset.mem_insert_of_mem hj))

theorem sigma [Fintype ι] (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
    (z : ι → ℤ) (h : ∀ i, HasEuler (Y i) (z i)) : HasEuler (Σ i, Y i) (∑ i, z i) := by
  have he (i : ι) : {x : Σ i, Y i | x.1 = i} = Set.range (@Sigma.mk ι Y i) := by
    ext ⟨j,y⟩
    constructor
    · intro hj
      change j = i at hj
      subst j
      exact ⟨y,rfl⟩
    · rintro ⟨x,hx⟩
      exact congrArg Sigma.fst hx.symm
  apply fibers Sigma.fst z Finset.univ (fun _ => Finset.mem_univ _)
  · intro i
    rw [he]
    exact isOpen_range_sigmaMk
  · intro i _
    change HasEuler ↥{x : Σ i, Y i | x.1 = i} (z i)
    rw [he]
    have e : IsEmbedding (@Sigma.mk ι Y i) := IsOpenEmbedding.sigmaMk.isEmbedding
    exact transfer e.toHomeomorph.symm (h i)

end TorusLocalization.HasEuler
