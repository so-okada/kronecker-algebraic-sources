import KroneckerBLMMRFlagOperators
import KroneckerBLMMRFlagBinomial

/-!
# Products of singleton operators on radial vectors

Lemma 6 of the flag proof notes linked from ../BLMMR-PRIMITIVE.md reduces to a rule for one factor at each split of
an ordered list. The rule is imposed only at the subsets visited during
the evaluation. Labels outside the specified output can be discarded.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Form

variable {α : Type*} [DecidableEq α] (D : Form α)

/-- Restriction to indices contained in a fixed ambient set. This
strengthening permits evaluation of the tail at either R or R ∖ {a}. -/
private theorem filter_below (l : List α) (e : ℤ) (v : Vec α) (W R : Finset α)
    (h : R ⊆ W) :
    D.product (fun _ => e) (l.map (fun i => {i})) v R =
      D.product (fun _ => e)
        ((l.filter (fun i => decide (i ∈ W))).map (fun i => {i})) v R := by
  induction l generalizing R with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a ∈ W
    · have hl : (a :: l).filter (fun i => decide (i ∈ W)) =
          a :: l.filter (fun i => decide (i ∈ W)) := by simp [ha]
      have hd : R \ {a} ⊆ W := fun _ hx => h (Finset.mem_sdiff.mp hx).1
      rw [hl]
      simp only [List.map_cons, product_cons, factor, N, ih R h, ih (R \ {a}) hd]
    · have hl : (a :: l).filter (fun i => decide (i ∈ W)) =
          l.filter (fun i => decide (i ∈ W)) := by simp [ha]
      have hn : ¬ ({a} : Finset α) ⊆ R :=
        fun hs => ha (h (hs (Finset.mem_singleton_self a)))
      rw [hl]
      simp only [List.map_cons, product_cons, factor, N, ite_eq_right hn, mul_zero, add_zero, ih R h]

/-- A singleton can never add a label outside the final subset. -/
theorem product_singletons_filter (l : List α) (e : ℤ) (v : Vec α) (R : Finset α) :
    D.product (fun _ => e) (l.map (fun i => {i})) v R =
      D.product (fun _ => e)
        ((l.filter (fun i => decide (i ∈ R))).map (fun i => {i})) v R :=
  D.filter_below l e v R R (fun _ hx => hx)

private theorem move_insert (a : α) (U V : Finset α) :
    insert a U ∪ V = U ∪ insert a V := by
  ext i
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

/-- The first label is processed last. In the term retaining it, it is
part of the fixed front during the recursive evaluation, increasing c by
one. In the other term it is added with multiplier c minus the tail length. -/
theorem product_singletons_radial (l : List α) (e : ℤ) (front : Finset α)
    (c : ℕ) (v : Vec α) (f : ℕ → ℤ)
    (hn : l.Nodup) (hd : Disjoint front l.toFinset)
    (hz : ∀ (left : List α) (i : α) (right : List α), l = left ++ i :: right →
      ∀ A : Finset α, A ⊆ left.toFinset →
        e * D.z {i} (front ∪ (A ∪ insert i right.toFinset)) =
          (c : ℤ) + A.card - right.length)
    (hv : ∀ A : Finset α, A ⊆ l.toFinset →
      v (front ∪ A) = (A.card.factorial : ℤ) * f A.card) :
    D.product (fun _ => e) (l.map (fun i => {i})) v (front ∪ l.toFinset) =
      radial c l.length f := by
  induction l generalizing front c f with
  | nil =>
    have h := hv ∅ (by simp)
    simpa [product_nil, radial_zero] using h
  | cons a l ih =>
    obtain ⟨ha, hn'⟩ := List.nodup_cons.mp hn
    have ha' : a ∉ l.toFinset := by simpa using ha
    rw [List.toFinset_cons] at hd hv
    have hf : a ∉ front :=
      fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self a _)
    have hd₀ : Disjoint front l.toFinset :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        Finset.disjoint_left.mp hd h₁ (Finset.mem_insert_of_mem h₂)
    have hd₁ : Disjoint (insert a front) l.toFinset := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi h
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha' h
      · exact Finset.disjoint_left.mp hd₀ hi h
    have hz₀ : ∀ (left : List α) (i : α) (right : List α), l = left ++ i :: right →
        ∀ A : Finset α, A ⊆ left.toFinset →
          e * D.z {i} (front ∪ (A ∪ insert i right.toFinset)) =
            (c : ℤ) + A.card - right.length := by
      intro left i right he A hA
      exact hz (a :: left) i right (by rw [he]; rfl) A
        (by rw [List.toFinset_cons]; exact fun _ h => Finset.mem_insert_of_mem (hA h))
    have hz₁ : ∀ (left : List α) (i : α) (right : List α), l = left ++ i :: right →
        ∀ A : Finset α, A ⊆ left.toFinset →
          e * D.z {i} (insert a front ∪ (A ∪ insert i right.toFinset)) =
            ((c+1 : ℕ) : ℤ) + A.card - right.length := by
      intro left i right he A hA
      have hnot : a ∉ A := by
        intro h
        apply ha
        rw [he]
        exact List.mem_append.mpr (Or.inl (List.mem_toFinset.mp (hA h)))
      have h := hz (a :: left) i right (by rw [he]; rfl) (insert a A)
        (by rw [List.toFinset_cons]; exact Finset.insert_subset_insert a hA)
      have hm : insert a front ∪ (A ∪ insert i right.toFinset) =
          front ∪ (insert a A ∪ insert i right.toFinset) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [hm, h, Finset.card_insert_of_notMem hnot]
      push_cast
      ring
    have hv₀ : ∀ A : Finset α, A ⊆ l.toFinset →
        v (front ∪ A) = (A.card.factorial : ℤ) * f A.card :=
      fun A hA => hv A (fun _ h => Finset.mem_insert_of_mem (hA h))
    have hv₁ : ∀ A : Finset α, A ⊆ l.toFinset →
        v (insert a front ∪ A) =
          (A.card.factorial : ℤ) * (((A.card : ℤ) + 1) * f (A.card+1)) := by
      intro A hA
      have hnot : a ∉ A := fun h => ha' (hA h)
      rw [move_insert, hv (insert a A) (Finset.insert_subset_insert a hA),
        Finset.card_insert_of_notMem hnot, Nat.factorial_succ]
      push_cast
      ring
    have h₀ := ih front c f hn' hd₀ hz₀ hv₀
    have h₁ := ih (insert a front) (c+1) (fun k => ((k : ℤ)+1) * f (k+1))
      hn' hd₁ hz₁ hv₁
    have hhead : e * D.z {a} (front ∪ insert a l.toFinset) = (c : ℤ) - l.length := by
      simpa using hz [] a l rfl ∅ (by simp)
    have hsub : ({a} : Finset α) ⊆ front ∪ insert a l.toFinset := by simp
    have hrem : (front ∪ insert a l.toFinset) \ {a} = front ∪ l.toFinset := by
      ext i
      by_cases he : i = a
      · subst i
        simp [hf, ha']
      · simp [he]
    rw [move_insert] at h₁
    simp only [List.toFinset_cons, List.map_cons, List.length_cons, product_cons, factor, N,
      ite_eq_left hsub, hrem, h₀, h₁, radial_succ]
    rw [← mul_assoc e, hhead]

end BLMMRPrimitive.Flags.Form
