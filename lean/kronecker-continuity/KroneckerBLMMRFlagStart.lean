import KroneckerBLMMRFlagSorted

/-!
# The singleton product in the first chamber

When only singleton factors have nonzero coefficients, removing all
other factors gives the initial product. The order on disjoint pairs
identifies that product with the two lists of arm labels.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem sweep_start (D : Form Label) (x : Vec Label) (f : Finset Label → ℚ)
    (L : Finset Label) (l k : List (Finset Label)) (hn : l.Nodup)
    (hm : ∀ R, R ∈ l ↔ R ⊆ L ∧ R.Nonempty) (ho : InOrder f l)
    (hk : k.Nodup) (hkm : ∀ R, R ∈ k ↔ R ⊆ L ∧ R.card = 1) (hko : InOrder f k)
    (hx : ∀ R ⊆ L, R.Nonempty → x R = if R.card = 1 then 1 else 0) :
    D.Sweep (fun _ => 1) k x l := by
  let P := fun R : Finset Label => decide (R.card = 1)
  have hne (R : Finset Label) (h : R.card = 1) : R.Nonempty :=
    Finset.card_pos.mp (by omega)
  have h₁ : D.Sweep (fun _ => 1) k x k := by
    apply Form.Sweep.same
    intro R hr
    obtain ⟨hs, hc⟩ := (hkm R).mp hr
    rw [hx R hs (hne R hc), ite_eq_left hc]
  have h₂ : D.Sweep x l x (l.filter P) := by
    apply sweep_filter
    intro R hr hp
    obtain ⟨hs, he⟩ := (hm R).mp hr
    have hc : R.card ≠ 1 := by simpa [P] using hp
    rw [hx R hs he, ite_eq_right hc]
  have hmem (R : Finset Label) : R ∈ k ↔ R ∈ l.filter P := by
    rw [hkm, List.mem_filter, hm]
    simp only [P, decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.1, hne R h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hsort : InOrder f (l.filter P) := List.Pairwise.filter P ho
  exact h₁.trans ((sweep_order D x hk (hn.filter P) hmem hko hsort).trans h₂.symm)

theorem singleton_list {L : Finset Label} {l k : List Label}
    (h₁ : Arm false L l) (h₂ : Arm true L k) :
    ((singles l).reverse ++ singles k).Nodup ∧
      ∀ R, R ∈ (singles l).reverse ++ singles k ↔ R ⊆ L ∧ R.card = 1 := by
  have hi : Function.Injective (fun i : Label => ({i} : Finset Label)) := by
    intro i j h
    simpa using h
  constructor
  · refine List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (h₁.nodup.map hi), h₂.nodup.map hi, ?_⟩
    intro R hr T ht
    obtain ⟨i, hil, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
    obtain ⟨j, hjk, rfl⟩ := List.mem_map.mp ht
    intro he
    have hij : i = j := hi he
    subst j
    have hf := ((h₁.labels i).mp hil).2
    have ht' := ((h₂.labels i).mp hjk).2
    exact Bool.false_ne_true (hf.symm.trans ht')
  · intro R
    rw [List.mem_append, List.mem_reverse]
    constructor
    · rintro (hr | hr)
      · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hr
        exact ⟨Finset.singleton_subset_iff.mpr ((h₁.labels i).mp hi').1,
          Finset.card_singleton i⟩
      · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hr
        exact ⟨Finset.singleton_subset_iff.mpr ((h₂.labels i).mp hi').1,
          Finset.card_singleton i⟩
    · rintro ⟨hs, hc⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      have hil := Finset.singleton_subset_iff.mp hs
      cases he : i.1 with
      | false => exact Or.inl (List.mem_map.mpr ⟨i, (h₁.labels i).mpr ⟨hil, he⟩, rfl⟩)
      | true => exact Or.inr (List.mem_map.mpr ⟨i, (h₂.labels i).mpr ⟨hil, he⟩, rfl⟩)

end BLMMRPrimitive.Flags
