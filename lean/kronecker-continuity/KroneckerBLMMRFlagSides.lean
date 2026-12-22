import KroneckerBLMMRFlagPartitions

/-!
# Stability tests immediately to either side of an isolated wall

On the union of the crossing pair the strict test in an adjacent chamber
is the weak test at the wall, with one member of the pair excluded.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {L S T A B R : Finset Label} {w : Label → ℚ} {x c y : ℚ}

theorem slope_partition_le_iff (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hu : A ∪ B = R) :
    slope w x A ≤ slope w x R ↔ slope w x A ≤ slope w x B := by
  have neg (U : Finset Label) : slope (fun i => -w i) (-x) U = -slope w x U := by
    rw [slope, slope, mean, mean, Finset.sum_neg_distrib]
    ring
  simpa only [neg, neg_lt_neg_iff, not_lt] using
    not_congr (slope_partition_iff (w := fun i => -w i) (x := -x) hd ha hb hu)

private theorem wall_test (hg : Generic L w) (h : Tied L w c S T)
    (preserve : ∀ {U V : Finset Label}, U ∈ family L → V ∈ family L → Disjoint U V →
      slope w c U < slope w c V → slope w x U < slope w x V)
    (ht : slope w x S < slope w x T)
    (ha : A.Nonempty) (hs : A ⊆ S ∪ T) (hn : A ≠ S ∪ T) :
    slope w x A < slope w x (S ∪ T) ↔ slope w c A ≤ slope w c (S ∪ T) ∧ A ≠ T := by
  let B := (S ∪ T) \ A
  have hu : A ∪ B = S ∪ T := by
    unfold B
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hs]
  have hd : Disjoint A B :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hb : B.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro he
    rw [he, Finset.union_empty] at hu
    exact hn hu
  have huL : S ∪ T ⊆ L := Finset.union_subset (mem_family.mp h.1).1 (mem_family.mp h.2.1).1
  have ha' : A ∈ family L := mem_family.mpr ⟨fun _ hi => huL (hs hi), ha⟩
  have hb' : B ∈ family L := mem_family.mpr ⟨fun _ hi => huL (Finset.mem_sdiff.mp hi).1, hb⟩
  rw [slope_partition_iff (x := x) hd ha hb hu, slope_partition_le_iff (x := c) hd ha hb hu]
  rcases lt_trichotomy (slope w c A) (slope w c B) with hl | he | hr
  · refine iff_of_true (preserve ha' hb' hd hl) ⟨hl.le, ?_⟩
    have hlt := (slope_partition_iff hd ha hb hu).mpr hl
    have heq := slope_union h.2.2.1 (mem_family.mp h.1).2 (mem_family.mp h.2.1).2 h.2.2.2
    intro he
    rw [he, ← h.2.2.2, heq] at hlt
    exact lt_irrefl _ hlt
  · have tie : Tied L w c A B := ⟨ha', hb', hd, he⟩
    rcases hg.isolated h tie with ⟨hA,hB⟩ | ⟨hA,hB⟩
    · refine iff_of_true (by rw [hA,hB]; exact ht) ⟨he.le, ?_⟩
      exact fun heq => ht.ne (congrArg (slope w x) (hA.symm.trans heq))
    · refine iff_of_false ?_ (fun hh => hh.2 hA)
      rw [hA,hB]
      exact not_lt_of_ge ht.le
  · exact iff_of_false (not_lt_of_ge (preserve hb' ha' hd.symm hr).le)
      (fun hh => (not_le_of_gt hr) hh.1)

theorem wall_test_left (hg : Generic L w) (hx : x ∉ times L w) (hxc : x < c)
    (h₁ : Clear L w x c) (h : Tied L w c S T) (hr : rate T < rate S)
    (ha : A.Nonempty) (hs : A ⊆ S ∪ T) (hn : A ≠ S ∪ T) :
    slope w x A < slope w x (S ∪ T) ↔ slope w c A ≤ slope w c (S ∪ T) ∧ A ≠ T := by
  have ht := (slope_turn hxc (show c < c + 1 by linarith) h.2.2.2 hr).1
  exact wall_test hg h (fun hu hv hd => h₁.backward hg hxc hx hu hv hd) ht ha hs hn

theorem wall_test_right (hg : Generic L w) (hy : y ∉ times L w) (hcy : c < y)
    (h₂ : Clear L w c y) (h : Tied L w c S T) (hr : rate T < rate S)
    (ha : A.Nonempty) (hs : A ⊆ S ∪ T) (hn : A ≠ S ∪ T) :
    slope w y A < slope w y (S ∪ T) ↔ slope w c A ≤ slope w c (S ∪ T) ∧ A ≠ S := by
  have ht := (slope_turn (show c - 1 < c by linarith) hcy h.2.2.2 hr).2
  rw [Finset.union_comm S T] at hs hn ⊢
  exact wall_test hg h.flip (fun hu hv hd => h₂.forward hg hcy hy hu hv hd) ht ha hs hn

end BLMMRPrimitive.Flags
