import KroneckerBLMMRFlagTimes

/-!
# Stability comparisons on disjoint partitions

For each induced jump set the complementary jump set gives an equivalent
slope test. At an isolated wall, every partition of a support other than
the union of the crossing pair has the same strict comparison on both sides.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {L S T R A B : Finset Label} {w : Label → ℚ} {x c y : ℚ}

theorem slope_partition_iff (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hu : A ∪ B = R) :
    slope w x A < slope w x R ↔ slope w x A < slope w x B := by
  subst R
  have hn : (A ∪ B).Nonempty := ha.mono Finset.subset_union_left
  have hc : (0 : ℚ) < (A ∪ B).card := by exact_mod_cast Finset.card_pos.mpr hn
  have hc' : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hb
  have he : slope w x (A ∪ B) * (A ∪ B).card =
      slope w x A * A.card + slope w x B * B.card := by
    rw [slope_mul_card w x hn, slope_mul_card w x ha, slope_mul_card w x hb,
      Finset.sum_union hd, size_union hd, Nat.cast_add]
    ring
  have he' : slope w x A * (A ∪ B).card =
      slope w x A * A.card + slope w x A * B.card := by
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add, mul_add]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [he', he] at hm
    by_contra! hn'
    linarith only [hm, mul_le_mul_of_nonneg_right hn' hc'.le]
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc'
    by_contra! hn'
    have hl := mul_le_mul_of_nonneg_right hn' hc.le
    rw [he, he'] at hl
    linarith only [hl, hm]

def SameTests (w : Label → ℚ) (x y : ℚ) (R : Finset Label) : Prop :=
  ∀ A B : Finset Label, Disjoint A B → A.Nonempty → B.Nonempty → A ∪ B = R →
    (slope w x A < slope w x B ↔ slope w y A < slope w y B)

theorem SameTests.test (h : SameTests w x y R) (hd : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty) (hu : A ∪ B = R) :
    slope w x A < slope w x R ↔ slope w y A < slope w y R := by
  rw [slope_partition_iff (x := x) hd ha hb hu, slope_partition_iff (x := y) hd ha hb hu]
  exact h A B hd ha hb hu

theorem SameTests.proper (h : SameTests w x y R) (ha : A.Nonempty)
    (hs : A ⊆ R) (hn : A ≠ R) :
    slope w x A < slope w x R ↔ slope w y A < slope w y R := by
  have hu : A ∪ (R \ A) = R := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hs]
  have hd : Disjoint A (R \ A) :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hb : (R \ A).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro he
    rw [he, Finset.union_empty] at hu
    exact hn hu
  exact h.test hd ha hb hu

private theorem parts_mem (ha : A.Nonempty) (hb : B.Nonempty)
    (hu : A ∪ B = R) (hr : R ⊆ L) : A ∈ family L ∧ B ∈ family L := by
  subst R
  exact ⟨mem_family.mpr ⟨fun _ hi => hr (Finset.mem_union.mpr (.inl hi)), ha⟩,
    mem_family.mpr ⟨fun _ hi => hr (Finset.mem_union.mpr (.inr hi)), hb⟩⟩

theorem same_tests_clear (hg : Generic L w) (hx : x ∉ times L w) (hy : y ∉ times L w)
    (hxy : x < y) (hc : Clear L w x y) (hr : R ⊆ L) : SameTests w x y R := by
  intro A B hd ha hb hu
  obtain ⟨ha', hb'⟩ := parts_mem ha hb hu hr
  exact ⟨hc.forward hg hxy hy ha' hb' hd, hc.backward hg hxy hx ha' hb' hd⟩

theorem same_tests_across (hg : Generic L w) (hx : x ∉ times L w) (hy : y ∉ times L w)
    (hxc : x < c) (hcy : c < y) (h₁ : Clear L w x c) (h₂ : Clear L w c y)
    (h : Tied L w c S T) (hr : R ⊆ L) (hne : R ≠ S ∪ T) : SameTests w x y R := by
  intro A B hd ha hb hu
  obtain ⟨ha', hb'⟩ := parts_mem ha hb hu hr
  have distinct : slope w c A ≠ slope w c B := by
    intro he
    have tie : Tied L w c A B := ⟨ha', hb', hd, he⟩
    apply hne
    rcases hg.isolated h tie with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [← hu, hA, hB]
    · rw [← hu, hA, hB, Finset.union_comm]
  rcases lt_or_gt_of_ne distinct with hl | hl
  · exact iff_of_true (h₁.backward hg hxc hx ha' hb' hd hl)
      (h₂.forward hg hcy hy ha' hb' hd hl)
  · exact iff_of_false (not_lt_of_ge (h₁.backward hg hxc hx hb' ha' hd.symm hl).le)
      (not_lt_of_ge (h₂.forward hg hcy hy hb' ha' hd.symm hl).le)

end BLMMRPrimitive.Flags
