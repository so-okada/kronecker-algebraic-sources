import KroneckerBLMMRFlagPartitions
import KroneckerBLMMRFlagExtreme
import KroneckerCoprimeKingNumerator

/-!
# The final chamber in coprime dimensions

The King degrees of a proper nonempty subset and its complement have
opposite signs. The final chamber therefore orders the two parts strictly.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem final_test {L A : Finset Label} {w : Label → ℚ} {y : ℚ}
    (hg : Generic L w) (hy : ∀ c ∈ times L w, c < y)
    (hc : (size false L).Coprime (size true L))
    (ha : A.Nonempty) (hs : A ⊆ L) (hn : A ≠ L) :
    slope w y A < slope w y L ↔
      (size false L : ℤ) * size true A - (size true L : ℤ) * size false A < 0 := by
  have hu : A ∪ (L \ A) = L := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hs]
  have hd : Disjoint A (L \ A) :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hb : (L \ A).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro he
    rw [he, Finset.union_empty] at hu
    exact hn hu
  have hA : A ∈ family L := mem_family.mpr ⟨hs, ha⟩
  have hB : (L \ A) ∈ family L :=
    mem_family.mpr ⟨fun _ hi => (Finset.mem_sdiff.mp hi).1, hb⟩
  -- Only the weights enter the degree, so the arrow count is immaterial.
  let D := kronecker 0 (size false L) (size true L)
  have hsum : D.degree (L \ A) + D.degree A = 0 := by
    rw [D.degree_split hs]
    unfold D
    rw [label_degree, Recurrence.delta, mul_comm, sub_self]
  have he : D.degree A =
      (size false L : ℤ) * size true A - (size true L : ℤ) * size false A :=
    label_degree 0 (size false L) (size true L) A
  have hne : D.degree A ≠ 0 := by
    rw [he]
    intro hz
    have hz' : size true L * size false A = size false L * size true A := by
      exact_mod_cast (sub_eq_zero.mp hz).symm
    rcases KroneckerCoprimeKingNumerator.equality_zero_or_full hc
        (size_mono false hs) (size_mono true hs) hz' with ⟨hf, ht⟩ | ⟨hf, ht⟩
    · exact size_nonzero ha.ne_empty (by rw [hf, ht])
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hn⟩)
      rw [card_eq_sizes A, card_eq_sizes L, hf, ht] at hlt
      exact lt_irrefl _ hlt
  rw [slope_partition_iff hd ha hb hu, ← he]
  rcases lt_or_gt_of_ne hne with h | h
  · have hp : 0 < D.degree (L \ A) := by omega
    exact iff_of_true (positive_before_negative (m := 0) (r := size false L)
      (s := size true L) hB hA hd.symm hp h hy hg) h
  · have hm : D.degree (L \ A) < 0 := by omega
    have hl := positive_before_negative (m := 0) (r := size false L)
      (s := size true L) hA hB hd h hm hy hg
    exact iff_of_false (not_lt_of_ge hl.le) (not_lt_of_ge h.le)

end BLMMRPrimitive.Flags
