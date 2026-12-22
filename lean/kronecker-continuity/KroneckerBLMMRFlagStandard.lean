import KroneckerBLMMRFlagAdapted

/-!
# Realizing a prescribed jump set

For a subset of the labels take the vectors supported on that subset.
Each permitted coordinate vector witnesses a jump. Conversely every
jump coordinate can be nonzero by surjectivity of pivot restriction.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

/-- The pair of coordinate subspaces supported on T. -/
def coordinatePair (R T : Finset Label) : Spaces R := fun t =>
  { carrier := {x | ∀ j : ↥(part t R), j.val ∉ T → x j = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := by
      intro x y hx hy j hj
      rw [Pi.add_apply, hx j hj, hy j hj, add_zero]
    smul_mem' := by
      intro c x hx j hj
      rw [Pi.smul_apply, hx j hj, smul_zero] }

theorem jumps_coordinatePair {R T : Finset Label} (ht : T ⊆ R) :
    jumps (coordinatePair R T) = T := by
  let U := coordinatePair R T
  change jumps U = T
  ext i
  constructor
  · intro hi
    let p : ↥(part i.1 (jumps U)) := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    let j : ↥(part i.1 R) := ⟨i, Finset.mem_filter.mpr ⟨jumps_subset U hi, rfl⟩⟩
    obtain ⟨e, he, _⟩ := pivot_restriction (U := U) rfl i.1
    obtain ⟨x, hx⟩ := e.surjective (fun _ => 1)
    by_contra hn
    have hz : x.val j = 0 := x.property j hn
    have hc := he x p j rfl
    rw [hx, hz] at hc
    exact one_ne_zero hc
  · intro hi
    let j : ↥(part i.1 R) := ⟨i, Finset.mem_filter.mpr ⟨ht hi, rfl⟩⟩
    let y : Fibre R i.1 := fun k => if k = j then 1 else 0
    have hy : y ∈ U i.1 := by
      intro k hk
      have hne : k ≠ j := by
        intro he
        apply hk
        rw [he]
        exact hi
      simp [y, hne]
    have hj : j.val ∈ jumpSet i.1 R (U i.1) := by
      apply jumpSet_of_last i.1 R (U i.1) ⟨y, hy⟩ j
      · change y j ≠ 0
        simp [y]
      · intro k hk
        have hne : k ≠ j := by rintro rfl; exact lt_irrefl _ hk
        change y k = 0
        simp [y, hne]
    rw [← part_jumps] at hj
    exact (Finset.mem_filter.mp hj).1

/-- Every ordered disjoint partition has an adapted pair, including
partitions with one or both parts empty. -/
theorem exists_adapted_pair {R S T : Finset Label} (hd : Disjoint S T) (he : S ∪ T = R) :
    ∃ U : Spaces R, jumps U = T ∧ Nonempty (Adapted R S T U) := by
  have ht : T ⊆ R := by rw [← he]; exact Finset.subset_union_right
  have hj := jumps_coordinatePair ht
  exact ⟨coordinatePair R T, hj, adapted_exists hd he hj⟩

end BLMMRPrimitive.Flags
end
