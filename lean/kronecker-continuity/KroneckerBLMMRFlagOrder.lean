import KroneckerBLMMRFlagLift

/-!
# Reordering overlapping factors

For each disjoint pair the larger slope comes first. This is enough to
compare two lists by moving each required head past factors meeting it.
In particular the proof needs no order on ties between overlapping sets.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

def InOrder (f : Finset Label → ℚ) (l : List (Finset Label)) : Prop :=
  l.Pairwise (fun S T => Disjoint S T → f T < f S)

private theorem prepend_same (D : Form Label) (x : Vec Label) (S : Finset Label)
    {l k : List (Finset Label)} (h : D.Sweep x l x k) :
    D.Sweep x (S :: l) x (S :: k) := by
  have hs : D.Sweep x [S] x [S] := .same (fun _ _ => rfl)
  exact hs.append h

private theorem move_past (D : Form Label) (x : Vec Label) (S : Finset Label)
    (p q : List (Finset Label)) (h : ∀ T ∈ p, ¬Disjoint S T) :
    D.Sweep x (S :: (p ++ q)) x (p ++ S :: q) := by
  induction p with
  | nil => exact .same (fun _ _ => rfl)
  | cons T p ih =>
    have swap : D.Sweep x [S, T] x [T, S] := .swap (h T List.mem_cons_self)
    have tail : D.Sweep x (p ++ q) x (p ++ q) := .same (fun _ _ => rfl)
    have rest := ih (fun R hr => h R (List.mem_cons_of_mem T hr))
    exact (swap.append tail).trans (prepend_same D x T rest)

/-- Any two orderings of the same collection that respect the strict
slope comparison on disjoint pairs differ by overlap swaps. -/
theorem sweep_order (D : Form Label) (x : Vec Label) {f : Finset Label → ℚ}
    {l k : List (Finset Label)} (hl : l.Nodup) (hk : k.Nodup)
    (hm : ∀ R, R ∈ l ↔ R ∈ k) (ho : InOrder f l) (hp : InOrder f k) :
    D.Sweep x l x k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact .same (fun _ _ => rfl)
    | cons T k => exact (List.not_mem_nil ((hm T).mpr List.mem_cons_self)).elim
  | cons S l ih =>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hm S).mp List.mem_cons_self)
    obtain ⟨hs, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨hnp, hnq, hne⟩ := List.nodup_append.mp hk
    obtain ⟨hsq, hnq'⟩ := List.nodup_cons.mp hnq
    have hs' : S ∉ p ++ q := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hne S h S List.mem_cons_self rfl
      · exact hsq h
    have hn : (p ++ q).Nodup :=
      List.nodup_append.mpr ⟨hnp, hnq', fun R hr T ht =>
        hne R hr T (List.mem_cons_of_mem S ht)⟩
    have hm' (R : Finset Label) : R ∈ l ↔ R ∈ p ++ q := by
      by_cases he : R = S
      · subst R
        exact iff_of_false hs hs'
      · simpa only [List.mem_cons, List.mem_append, he, false_or] using hm R
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp ho
    obtain ⟨hleft, hright, hcross⟩ := List.pairwise_append.mp hp
    have horder : InOrder f (p ++ q) :=
      List.pairwise_append.mpr ⟨hleft, (List.pairwise_cons.mp hright).2,
        fun R hr T ht => hcross R hr T (List.mem_cons_of_mem S ht)⟩
    have hover (T : Finset Label) (ht : T ∈ p) : ¬Disjoint S T := by
      intro hd
      have ht' : T ∈ l := (hm' T).mpr (List.mem_append_left q ht)
      exact (lt_asymm (hhead T ht' hd)) (hcross T ht S List.mem_cons_self hd.symm)
    exact (prepend_same D x S (ih hl' hn hm' htail horder)).trans
      (move_past D x S p q hover)

/-- Remove any collection of zero factors, preserving the order of the rest. -/
theorem sweep_filter (D : Form Label) (x : Vec Label) (l : List (Finset Label))
    (P : Finset Label → Bool) (h : ∀ S ∈ l, P S = false → x S = 0) :
    D.Sweep x l x (l.filter P) := by
  induction l with
  | nil => exact .same (fun _ _ => rfl)
  | cons S l ih =>
    have ht := ih (fun T hm => h T (List.mem_cons_of_mem S hm))
    cases he : P S with
    | false =>
      have hz : D.Sweep x [S] x [] := .remove (h S List.mem_cons_self he)
      rw [List.filter_cons_of_neg (show ¬ P S by simp [he])]
      exact hz.append ht
    | true =>
      rw [List.filter_cons_of_pos he]
      exact prepend_same D x S ht

end BLMMRPrimitive.Flags
