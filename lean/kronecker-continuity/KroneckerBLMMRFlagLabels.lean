import KroneckerBLMMRFlagLift

/-!
# Choosing the two sets of flag labels

Use zero-based indices. The sink list encodes the order in the inverse
product, so it is decreasing. The source list is increasing.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem ordered_nodup {t : Bool} {l : List Label}
    (h : l.Pairwise (precedes t)) : l.Nodup := by
  apply h.imp
  intro i j hij he
  subst j
  cases t <;> simp [precedes] at hij

private theorem arm_card {t : Bool} {L : Finset Label} {l : List Label}
    (h : Arm t L l) : size t L = l.length := by
  have hp : part t L = l.toFinset := by
    ext i
    rw [part, Finset.mem_filter, List.mem_toFinset, h.labels]
  rw [size, hp, List.toFinset_card_of_nodup h.nodup]

/-- The label set and the two ordered lists exist for all dimensions,
including a vertex with no labels. -/
theorem arms_exist (a b : ℕ) :
    ∃ (L : Finset Label) (l k : List Label),
      size false L = a ∧ size true L = b ∧ Arm false L l ∧ Arm true L k := by
  let l : List Label := ((List.range a).map (fun i => (false,i))).reverse
  let k : List Label := (List.range b).map (fun i => (true,i))
  let L := l.toFinset ∪ k.toFinset
  have hl : l.Pairwise (precedes false) := by
    unfold l
    rw [List.pairwise_reverse, List.pairwise_map]
    exact List.pairwise_lt_range
  have hk : k.Pairwise (precedes true) := by
    unfold k
    rw [List.pairwise_map]
    exact List.pairwise_lt_range
  have hl₁ (i : Label) (hi : i ∈ l) : i.1 = false := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    rfl
  have hk₁ (i : Label) (hi : i ∈ k) : i.1 = true := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    rfl
  have left : Arm false L l := by
    refine ⟨ordered_nodup hl, hl, ?_⟩
    intro i
    simp only [L, Finset.mem_union, List.mem_toFinset]
    constructor
    · exact fun hi => ⟨.inl hi, hl₁ i hi⟩
    · rintro ⟨h | h, he⟩
      · exact h
      · exact (Bool.false_ne_true (he.symm.trans (hk₁ i h))).elim
  have right : Arm true L k := by
    refine ⟨ordered_nodup hk, hk, ?_⟩
    intro i
    simp only [L, Finset.mem_union, List.mem_toFinset]
    constructor
    · exact fun hi => ⟨.inr hi, hk₁ i hi⟩
    · rintro ⟨h | h, he⟩
      · exact (Bool.false_ne_true ((hl₁ i h).symm.trans he)).elim
      · exact h
  refine ⟨L, l, k, ?_, ?_, left, right⟩
  · rw [arm_card left]
    simp [l]
  · rw [arm_card right]
    simp [k]

end BLMMRPrimitive.Flags
