import KroneckerBLMMRFlagLoci

/-!
# Equal-slope parts at an isolated wall

If a proper nonempty subset has the slope of the whole support, its
complement has that slope as well. Isolation then identifies the two
parts with the subsets defining the wall.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {L S T R : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem Tied.left_slope (h : Tied L w c S T) :
    slope w c S = slope w c (S ∪ T) :=
  slope_union h.2.2.1 (mem_family.mp h.1).2 (mem_family.mp h.2.1).2 h.2.2.2

theorem Tied.right_slope (h : Tied L w c S T) :
    slope w c T = slope w c (S ∪ T) :=
  h.2.2.2.symm.trans h.left_slope

theorem Tied.equal_part (h : Tied L w c S T) (hg : Generic L w)
    (hne : R.Nonempty) (hs : R ⊆ S ∪ T) (hp : R ≠ S ∪ T)
    (he : slope w c R = slope w c (S ∪ T)) : R = S ∨ R = T := by
  let B := (S ∪ T) \ R
  have hu : R ∪ B = S ∪ T := by
    unfold B
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hs]
  have hd : Disjoint R B :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hb : B.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro hz
    rw [hz, Finset.union_empty] at hu
    exact hp hu
  have heq : slope w c R = slope w c B := by
    apply le_antisymm
    · exact (slope_partition_le_iff hd hne hb hu).mp he.le
    · exact le_of_not_gt fun hlt =>
        (not_lt_of_ge he.ge) ((slope_partition_iff hd hne hb hu).mpr hlt)
  have hL : S ∪ T ⊆ L :=
    Finset.union_subset (mem_family.mp h.1).1 (mem_family.mp h.2.1).1
  have tie : Tied L w c R B :=
    ⟨mem_family.mpr ⟨fun _ hi => hL (hs hi), hne⟩,
      mem_family.mpr ⟨fun _ hi => hL (Finset.mem_sdiff.mp hi).1, hb⟩, hd, heq⟩
  exact (hg.isolated h tie).imp And.left And.left

end BLMMRPrimitive.Flags
