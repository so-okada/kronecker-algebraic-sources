import KroneckerBLMMRFlagOrder

/-!
# Ordering the factors of a chamber

Choose a largest slope recursively. Ties are harmless because disjoint
labels have distinct slopes. A cut separating two classes of factors on
every disjoint pair can be made by commuting overlapping factors.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem ordered_exists (F : Finset (Finset Label)) (f : Finset Label → ℚ)
    (h : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T → f S ≠ f T) :
    ∃ l : List (Finset Label), l.Nodup ∧ (∀ R, R ∈ l ↔ R ∈ F) ∧ InOrder f l := by
  revert h
  refine Finset.strongInductionOn F ?_
  intro U ih hu
  by_cases hz : U = ∅
  · subst U
    exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  obtain ⟨S, hs, hmax⟩ := Finset.exists_max_image U f (Finset.ne_empty_iff_nonempty.mp hz)
  have lower : U.erase S ⊆ U := Finset.erase_subset _ _
  obtain ⟨l, hn, hm, ho⟩ := ih (U.erase S) (Finset.erase_ssubset hs)
    (fun A ha B hb => hu A (lower ha) B (lower hb))
  refine ⟨S :: l, List.nodup_cons.mpr ⟨?_, hn⟩, ?_, List.pairwise_cons.mpr ⟨?_, ho⟩⟩
  · rw [hm]
    exact Finset.notMem_erase _ _
  · intro R
    by_cases he : R = S
    · subst R
      simp [hs]
    · simp [hm R, he]
  · intro T ht hd
    have ht' := lower ((hm T).mp ht)
    exact lt_of_le_of_ne (hmax T ht') (hu S hs T ht' hd).symm

theorem ordered_split {l : List (Finset Label)} {f : Finset Label → ℚ}
    (D : Form Label) (x : Vec Label) (P : Finset Label → Bool)
    (hn : l.Nodup) (ho : InOrder f l)
    (h : ∀ S ∈ l, ∀ T ∈ l, P S = true → P T = false → Disjoint S T → f T < f S) :
    D.Sweep x l x (l.filter P ++ l.filter (fun S => !(P S))) := by
  refine sweep_order D x hn ?_ ?_ ho ?_
  · refine List.nodup_append'.mpr ⟨hn.filter _, hn.filter _, ?_⟩
    intro R h₁ h₂
    have hp := (List.mem_filter.mp h₁).2
    have hq := (List.mem_filter.mp h₂).2
    simp [hp] at hq
  · intro R
    cases he : P R <;> simp [he]
  · unfold InOrder at ho ⊢
    refine List.pairwise_append.mpr ⟨ho.filter _, ho.filter _, ?_⟩
    intro S hs T ht
    obtain ⟨hs', hp⟩ := List.mem_filter.mp hs
    obtain ⟨ht', hq⟩ := List.mem_filter.mp ht
    exact h S hs' T ht' hp (by simpa using hq)

end BLMMRPrimitive.Flags
