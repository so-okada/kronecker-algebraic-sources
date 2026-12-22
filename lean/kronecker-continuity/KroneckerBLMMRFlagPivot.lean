import KroneckerBLMMRFlagInduced

/-!
# Pivot coordinates for an induced flag

The last nonzero coordinate of a vector belongs to the jump set.
Restriction to the jumps therefore detects both vanishing and membership
in every step of the flag. The jump count gives surjectivity.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

/-- Restriction to the jump coordinates identifies an induced flag with
the coordinate flag on its jump set. -/
theorem pivot_restriction {R T : Finset Label} {U : Spaces R} (hj : jumps U = T) (t : Bool) :
    ∃ e : (U t) ≃ₗ[ℂ] Fibre T t,
      (∀ (x : U t) (i : ↥(part t T)) (j : ↥(part t R)), j.val = i.val → e x i = x.val j) ∧
      ∀ k (x : U t), e x ∈ stepSpace T t k ↔ x.val ∈ stepSpace R t k := by
  classical
  have hp : part t T = jumpSet t R (U t) := by rw [← hj, part_jumps]
  have hs : part t T ⊆ part t R := by rw [hp]; exact jumpSet_subset t R (U t)
  let a : ↥(part t T) → ↥(part t R) := fun i => ⟨i.val, hs i.property⟩
  let f : (U t) →ₗ[ℂ] Fibre T t :=
    { toFun := fun x i => x.val (a i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf (x : U t) (i : ↥(part t T)) (j : ↥(part t R)) (he : j.val = i.val) :
      f x i = x.val j :=
    congrArg x.val (show a i = j from Subtype.ext he.symm)
  have detect (x : U t) (i : ↥(part t R)) (hi : x.val i ≠ 0) :
      ∃ z : ↥(part t T), i.val.2 ≤ z.val.2 ∧ f x z ≠ 0 := by
    let P := Finset.univ.filter (fun j : ↥(part t R) => x.val j ≠ 0)
    have hi' : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    obtain ⟨j, hmem, hm⟩ := Finset.exists_max_image P (fun j => j.val.2) ⟨i, hi'⟩
    have hn : x.val j ≠ 0 := (Finset.mem_filter.mp hmem).2
    have hj' : j.val ∈ part t T := by
      rw [hp]
      apply jumpSet_of_last t R (U t) x j hn
      intro k hk
      by_contra hne
      exact (not_le_of_gt hk) (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    let z : ↥(part t T) := ⟨j.val, hj'⟩
    exact ⟨z, hm i hi', fun hz => hn ((hf x z j rfl).symm.trans hz)⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hz : f (x - y) = 0 := by rw [map_sub, h, sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    funext i
    change (x - y).val i = 0
    by_contra hi
    obtain ⟨z, _, hn⟩ := detect (x - y) i hi
    exact hn (congrFun hz z)
  have hr : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, ← size_jumps U t, hj]
    simp [size, Fibre]
  let e := LinearEquiv.ofBijective f ⟨hinj, LinearMap.range_eq_top.mp hr⟩
  refine ⟨e, hf, ?_⟩
  intro k x
  change f x ∈ stepSpace T t k ↔ x.val ∈ stepSpace R t k
  rw [mem_stepSpace, mem_stepSpace]
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨z, hle, hz⟩ := detect x i hn
    exact hz (h z (lt_of_lt_of_le hi hle))
  · intro h i hi
    exact h (a i) hi

end BLMMRPrimitive.Flags
end
