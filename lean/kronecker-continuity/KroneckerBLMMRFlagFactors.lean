import KroneckerBLMMRFlagInduced

/-!
# The two factors on the wall

A proper part of a factor cannot tie with its complement at the wall,
since the unique tied pair has a larger union. Thus a factor has the
same stable locus on the wall and just to its left.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {L R S T : Finset Label} {w : Label → ℚ} {x c : ℚ}

theorem tests_to_wall (hg : Generic L w) (hx : x ∉ times L w) (hxc : x < c)
    (hc : Clear L w x c) (h : Tied L w c S T) (hr : R ⊆ L) (hne : R ≠ S ∪ T) :
    SameTests w x c R := by
  intro A B hd ha hb hu
  have ha' : A ∈ family L := mem_family.mpr
    ⟨fun _ hi => hr (by rw [← hu]; exact Finset.mem_union.mpr (.inl hi)),ha⟩
  have hb' : B ∈ family L := mem_family.mpr
    ⟨fun _ hi => hr (by rw [← hu]; exact Finset.mem_union.mpr (.inr hi)),hb⟩
  refine ⟨?_,hc.backward hg hxc hx ha' hb' hd⟩
  intro he
  rcases lt_trichotomy (slope w c A) (slope w c B) with hl | hl | hl
  · exact hl
  · exfalso
    apply hne
    have tie : Tied L w c A B := ⟨ha',hb',hd,hl⟩
    rcases hg.isolated h tie with ⟨hA,hB⟩ | ⟨hA,hB⟩
    · rw [← hu,hA,hB]
    · rw [← hu,hA,hB,Finset.union_comm]
  · exact (not_lt_of_ge (hc.backward hg hxc hx hb' ha' hd.symm hl).le he).elim

theorem factor_loci (m : ℕ) (hg : Generic L w) (hx : x ∉ times L w) (hxc : x < c)
    (hc : Clear L w x c) (h : Tied L w c S T) :
    locus m w x S = locus m w c S ∧ locus m w x T = locus m w c T := by
  obtain ⟨hs,hS⟩ := mem_family.mp h.1
  obtain ⟨ht,hT⟩ := mem_family.mp h.2.1
  have hd := h.2.2.1
  constructor
  · apply locus_eq m (tests_to_wall hg hx hxc hc h hs ?_)
    obtain ⟨i,hi⟩ := hT
    intro he
    have hu : i ∈ S ∪ T := Finset.mem_union.mpr (.inr hi)
    rw [← he] at hu
    exact Finset.disjoint_left.mp hd hu hi
  · apply locus_eq m (tests_to_wall hg hx hxc hc h ht ?_)
    obtain ⟨i,hi⟩ := hS
    intro he
    have hu : i ∈ S ∪ T := Finset.mem_union.mpr (.inl hi)
    rw [← he] at hu
    exact Finset.disjoint_left.mp hd hi hu

end BLMMRPrimitive.Flags
