import KroneckerBLMMRFlagWallUnique

/-!
# Stability on the two intervals of the invariant-subspace lattice

For a pair U of wall slope, a subobject in the quotient corresponds
to an invariant W above U. Its jump labels are obtained by deleting
those of U. The partition criterion turns the strict inequality on W
into the strict inequality on these quotient labels.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R : Finset Label} {w : Label → ℚ} {c : ℚ} {A : Blocks m R R}
    {U V : Spaces R}

theorem jumps_mono (h : U ≤ V) : jumps U ⊆ jumps V :=
  Finset.union_subset_union (jumpSet_mono false R (h false)) (jumpSet_mono true R (h true))

theorem quotient_test (h : WallSubobject w c A U) (hu : U < V) :
    slope w c (jumps V \ jumps U) < slope w c R ↔ slope w c (jumps V) < slope w c R := by
  have hs := jumps_mono hu.le
  have hd : Disjoint (jumps V \ jumps U) (jumps U) :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hi).2 hj)
  have hn : (jumps V \ jumps U).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro he
    have hv := Finset.sdiff_union_of_subset hs
    rw [he,Finset.empty_union] at hv
    exact hu.ne (eq_of_le_of_jumps hu.le hv)
  have hne := jumps_nonempty h.2.1
  have he : jumps U ∪ (jumps V \ jumps U) = jumps V := by
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hs]
  rw [← h.2.2.2, ← not_le, ← slope_partition_le_iff hd.symm hne hn he, not_le]

def StableFactors (w : Label → ℚ) (c : ℚ) (A : Blocks m R R) (U : Spaces R) : Prop :=
  WallSubobject w c A U ∧
    (∀ V : Spaces R, Invariant A V → V ≠ ⊥ → V < U →
      slope w c (jumps V) < slope w c (jumps U)) ∧
    (∀ V : Spaces R, Invariant A V → U < V → V ≠ ⊤ →
      slope w c (jumps V \ jumps U) < slope w c R)

theorem stable_factors_of_unique (ha : SemistableAt w c A) (h : WallSubobject w c A U)
    (hu : ∀ V, WallSubobject w c A V → V = U) : StableFactors w c A U := by
  have strict (V : Spaces R) (hi : Invariant A V) (hn : V ≠ ⊥) (hp : V ≠ ⊤) (hne : V ≠ U) :
      slope w c (jumps V) < slope w c R :=
    lt_of_le_of_ne (ha V hi hn hp) (fun he => hne (hu V ⟨hi,hn,hp,he⟩))
  refine ⟨h,?_,?_⟩
  · intro V hi hn hv
    rw [h.2.2.2]
    exact strict V hi hn (ne_of_lt (hv.trans_le le_top)) hv.ne
  · intro V hi hv hp
    exact (quotient_test h hv).mpr (strict V hi (ne_of_gt (lt_of_le_of_lt bot_le hv)) hp hv.ne')

theorem StableFactors.apart (h : StableFactors w c A U) (hi : Invariant A V)
    (hn : V ≠ ⊥) (hp : V ≠ ⊤) (hne : V ≠ U) (hv : V ≤ U ∨ U ≤ V) :
    slope w c (jumps V) < slope w c R := by
  rcases hv with hv | hv
  · rw [← h.1.2.2.2]
    exact h.2.1 V hi hn (lt_of_le_of_ne hv hne)
  · have hl := lt_of_le_of_ne hv (Ne.symm hne)
    exact (quotient_test h.1 hl).mp (h.2.2 V hi hl hp)

end BLMMRPrimitive.Flags
