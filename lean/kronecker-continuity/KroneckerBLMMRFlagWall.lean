import KroneckerBLMMRFlagSorted
import KroneckerBLMMRFlagCrossing

/-!
# Isolating the three factors at a simple wall

The two orders f and g respect all strict comparisons of disjoint
sets at the wall u. Any extra set at the tied slope intersects each
of the three distinguished sets. It may follow the entire triple.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

structure SimpleWall (F : Finset (Finset Label)) (f g u : Finset Label → ℚ)
    (S T : Finset Label) : Prop where
  memS : S ∈ F
  memT : T ∈ F
  memH : S ∪ T ∈ F
  dis : Disjoint S T
  neS : S.Nonempty
  neT : T.Nonempty
  tieS : u S = u (S ∪ T)
  tieT : u T = u (S ∪ T)
  onlyPair : ∀ A ∈ F, ∀ B ∈ F, Disjoint A B → u A = u B →
    (A = S ∧ B = T) ∨ (A = T ∧ B = S)
  respect : ∀ A ∈ F, ∀ B ∈ F, Disjoint A B → u A < u B → f A < f B ∧ g A < g B
  turn : f S < f T ∧ g T < g S

namespace SimpleWall

variable {F : Finset (Finset Label)} {f g u : Finset Label → ℚ} {S T : Finset Label}

private theorem transfer {l : List (Finset Label)} (ho : InOrder u l)
    (hm : ∀ R ∈ l, R ∈ F)
    (h : ∀ A ∈ F, ∀ B ∈ F, Disjoint A B → u A < u B → f A < f B) :
    InOrder f l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons A l ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp ho
    have hl : ∀ R ∈ l, R ∈ F := fun R hr => hm R (List.mem_cons_of_mem A hr)
    refine List.pairwise_cons.mpr ⟨?_, ih ht hl⟩
    intro B hb hd
    exact h B (hl B hb) A (hm A List.mem_cons_self) hd.symm (hh B hb hd)

private theorem triple {H A B : Finset Label}
    (hA : ¬Disjoint H A) (hB : ¬Disjoint H B) (hlt : f B < f A) :
    InOrder f [H, A, B] := by
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, by simp⟩⟩
  · intro R hr hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hA hd).elim
    · exact (hB hd).elim
  · intro R hr _
    have he : R = B := by simpa using hr
    rw [he]
    exact hlt

private theorem distinct {H A B : Finset Label}
    (hA : H ≠ A) (hB : H ≠ B) (hAB : A ≠ B) :
    [H,A,B].Nodup :=
  List.nodup_cons.mpr ⟨by simp [hA,hB], List.nodup_cons.mpr ⟨by simp [hAB], by simp⟩⟩

/-- Choose one common high list and one common low list, allowing the
two disjoint factors to exchange their order between those lists. -/
theorem arrange (h : SimpleWall F f g u S T) :
    ∃ p q : List (Finset Label), ((p ++ [S ∪ T, T, S]) ++ q).Nodup ∧
      ((p ++ [S ∪ T, S, T]) ++ q).Nodup ∧
      (∀ R, R ∈ ((p ++ [S ∪ T, T, S]) ++ q) ↔ R ∈ F) ∧
      (∀ R, R ∈ ((p ++ [S ∪ T, S, T]) ++ q) ↔ R ∈ F) ∧
      InOrder f ((p ++ [S ∪ T, T, S]) ++ q) ∧ InOrder g ((p ++ [S ∪ T, S, T]) ++ q) := by
  classical
  let H := S ∪ T
  let central := fun R : Finset Label => R = H ∨ R = S ∨ R = T
  let outside := F.filter (fun R => ¬central R)
  have mem (R : Finset Label) : R ∈ outside ↔ R ∈ F ∧ ¬central R := Finset.mem_filter
  have center (R : Finset Label) (hr : central R) : R ∈ F ∧ u R = u H := by
    rcases hr with rfl | rfl | rfl
    · exact ⟨h.memH, rfl⟩
    · exact ⟨h.memS, h.tieS⟩
    · exact ⟨h.memT, h.tieT⟩
  have untied (A : Finset Label) (ha : A ∈ outside) (B : Finset Label) (hb : B ∈ F)
      (hd : Disjoint A B) : u A ≠ u B := by
    intro he
    obtain ⟨ha', hn⟩ := (mem A).mp ha
    rcases h.onlyPair A ha' B hb hd he with hst | hts
    · exact hn (.inr (.inl hst.1))
    · exact hn (.inr (.inr hts.1))
  have arrangePart (P : Finset Label → Prop) :
      ∃ l : List (Finset Label), l.Nodup ∧ (∀ R, R ∈ l ↔ R ∈ outside ∧ P R) ∧
        InOrder u l := by
    obtain ⟨l, hn, hm, ho⟩ := ordered_exists (outside.filter P) u (by
      intro A ha B hb hd
      exact untied A (Finset.mem_filter.mp ha).1 B
        ((mem B).mp (Finset.mem_filter.mp hb).1).1 hd)
    exact ⟨l, hn, fun R => (hm R).trans Finset.mem_filter, ho⟩
  obtain ⟨p, np, mp, op⟩ := arrangePart (fun R => u H < u R)
  obtain ⟨q, nq, mq, oq⟩ := arrangePart (fun R => u R ≤ u H)
  have pf (A : Finset Label) (ha : A ∈ p) : A ∈ F :=
    ((mem A).mp ((mp A).mp ha).1).1
  have qf (A : Finset Label) (ha : A ∈ q) : A ∈ F :=
    ((mem A).mp ((mq A).mp ha).1).1
  have join (v : Finset Label → ℚ) (b : List (Finset Label))
      (nb : b.Nodup) (mb : ∀ R, R ∈ b ↔ central R) (ob : InOrder v b)
      (hv : ∀ A ∈ F, ∀ B ∈ F, Disjoint A B → u A < u B → v A < v B) :
      ((p ++ b) ++ q).Nodup ∧ (∀ R, R ∈ ((p ++ b) ++ q) ↔ R ∈ F) ∧
        InOrder v ((p ++ b) ++ q) := by
    have cb (R : Finset Label) (hr : R ∈ b) := center R ((mb R).mp hr)
    refine ⟨?_, ?_, ?_⟩
    · refine List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨np, nb, ?_⟩, nq, ?_⟩
      · intro R hp hb
        exact ((mem R).mp ((mp R).mp hp).1).2 ((mb R).mp hb)
      · intro R hr hq
        rcases List.mem_append.mp hr with hp | hb
        · exact (not_lt.mpr ((mq R).mp hq).2) ((mp R).mp hp).2
        · exact ((mem R).mp ((mq R).mp hq).1).2 ((mb R).mp hb)
    · intro R
      rw [List.mem_append, List.mem_append, mp, mq, mb]
      constructor
      · rintro ((⟨ho,_⟩ | hc) | ⟨ho,_⟩)
        · exact ((mem R).mp ho).1
        · exact (center R hc).1
        · exact ((mem R).mp ho).1
      · intro hr
        by_cases hc : central R
        · exact .inl (.inr hc)
        have ho := (mem R).mpr ⟨hr,hc⟩
        rcases lt_or_ge (u H) (u R) with hlt | hle
        · exact .inl (.inl ⟨ho,hlt⟩)
        · exact .inr ⟨ho,hle⟩
    · have op' := transfer op pf hv
      have oq' := transfer oq qf hv
      refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨op',ob,?_⟩,oq',?_⟩
      · intro A ha B hb hd
        exact hv B (cb B hb).1 A (pf A ha) hd.symm
          (lt_of_eq_of_lt (cb B hb).2 ((mp A).mp ha).2)
      · intro A ha B hb hd
        rcases List.mem_append.mp ha with hap | hab
        · exact hv B (qf B hb) A (pf A hap) hd.symm
            (lt_of_le_of_lt ((mq B).mp hb).2 ((mp A).mp hap).2)
        · have hne := untied B ((mq B).mp hb).1 A (cb A hab).1 hd.symm
          exact hv B (qf B hb) A (cb A hab).1 hd.symm (lt_of_le_of_ne
            (((mq B).mp hb).2.trans (cb A hab).2.ge) hne)
  obtain ⟨i, hi⟩ := h.neS
  obtain ⟨j, hj⟩ := h.neT
  have hiH : i ∈ H := Finset.mem_union.mpr (.inl hi)
  have hjH : j ∈ H := Finset.mem_union.mpr (.inr hj)
  have hHS : ¬Disjoint H S := fun hd => Finset.disjoint_left.mp hd hiH hi
  have hHT : ¬Disjoint H T := fun hd => Finset.disjoint_left.mp hd hjH hj
  have nHS : H ≠ S := fun e => hHT (e.symm ▸ h.dis)
  have nHT : H ≠ T := fun e => hHS (e.symm ▸ h.dis.symm)
  have nST : S ≠ T := fun e => Finset.disjoint_left.mp h.dis hi (e ▸ hi)
  obtain ⟨n₁,m₁,o₁⟩ := join f [H,T,S] (distinct nHT nHS nST.symm)
    (by intro R; simp only [List.mem_cons, List.not_mem_nil, or_false, central]; tauto)
    (triple hHT hHS h.turn.1) (fun A ha B hb hd lt => (h.respect A ha B hb hd lt).1)
  obtain ⟨n₂,m₂,o₂⟩ := join g [H,S,T] (distinct nHS nHT nST)
    (by intro R; simp only [List.mem_cons, List.not_mem_nil, or_false, central])
    (triple hHS hHT h.turn.2) (fun A ha B hb hd lt => (h.respect A ha B hb hd lt).2)
  exact ⟨p,q,n₁,n₂,m₁,m₂,o₁,o₂⟩

end SimpleWall
end BLMMRPrimitive.Flags
