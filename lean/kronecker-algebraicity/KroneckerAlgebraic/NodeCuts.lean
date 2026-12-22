import KroneckerPaperNodeRestriction
import Mathlib.Data.Set.Card
/-! Node cuts, debts, block types and uniqueness in §3 (Definitions 3.9 and 3.11,
Lemmas 3.10 and 3.13–3.15). The cut induction uses the continuity project's
occurrence intervals and the load identities of `KroneckerPredecessor.IsNode`. -/
set_option autoImplicit false

noncomputable section
namespace KroneckerAlgebraic.NodeCuts
open KroneckerPredecessor

/-- The saturation conclusion of Lemma 3.2 for positive nonroot horizontal edges. -/
def Saturated {n : ℕ} (U : Word n) (p : Fin n → Fin n) : Prop :=
  ∀ x : Fin n, 1 ≤ x.val → IsHorizontal U x → 0 < (U x).grade →
    load U p n x = (U x).grade

/-- Equation (3.18). After cut i the next edge has zero-based index i.
Only the positive horizontal case uses the greatest assigned occurrence. -/
def nextCut {n : ℕ} (U : Word n) (p : Fin n → Fin n) (hs : Saturated U p)
    (i : ℕ) : ℕ :=
  if hi : 1 ≤ i ∧ i < n then
    let x : Fin n := ⟨i, hi.2⟩
    if hx : IsHorizontal U x ∧ 0 < (U x).grade then
      (nodeEnding U p x hx.1 (hs x hi.1 hx.1 hx.2) hx.2).val + 1
    else i + 1
  else i

private theorem bounds {n : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hp : ValidThrough U p n) (hs : Saturated U p) (i : ℕ) (hi : 1 ≤ i) (hn : i < n) :
    i < nextCut U p hs i ∧ nextCut U p hs i ≤ n := by
  simp only [nextCut, dite_eq_left (And.intro hi hn)]
  split
  · rename_i hx
    let x : Fin n := ⟨i, hn⟩
    have he := nodeEnding_spec U p x hx.1 (hs x hi hx.1 hx.2) hx.2
    exact ⟨Nat.lt_succ_of_lt (he.start_lt_end hp),
      Nat.succ_le_of_lt (nodeEnding U p x hx.1 (hs x hi hx.1 hx.2) hx.2).isLt⟩
  · exact ⟨Nat.lt_succ_self i, hn⟩

/-- Equations (3.17) and (3.18) from a specified initial cut. -/
def Follows (n : ℕ) (step : ℕ → ℕ) : ℕ → List ℕ → Prop
  | _, [] => False
  | i, j :: rest => j = i ∧
      if i = n then rest = []
      else i < step i ∧ step i ≤ n ∧ Follows n step (step i) rest

/-- Definition 3.9. The list includes both the initial cut 1 and the final cut n. -/
def nodeCutSeqs {n : ℕ} (U : Word n) (p : Fin n → Fin n) (hs : Saturated U p) :
    Set (List ℕ) := {xs | Follows n (nextCut U p hs) 1 xs}

private theorem unique_tail {n : ℕ} (step : ℕ → ℕ)
    (hb : ∀ i, 1 ≤ i → i < n → i < step i ∧ step i ≤ n)
    (fuel i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hf : n - i ≤ fuel) :
    ∃ xs : List ℕ, xs.length ≤ fuel + 1 ∧ ∀ ys, Follows n step i ys ↔ ys = xs := by
  induction fuel generalizing i with
  | zero =>
    have he : i = n := by omega
    refine ⟨[i], by simp, ?_⟩
    intro ys
    cases ys <;> simp [Follows, he]
  | succ k ih =>
    by_cases he : i = n
    · refine ⟨[i], by simp, ?_⟩
      intro ys
      cases ys <;> simp [Follows, he]
    · obtain ⟨hlt, hle⟩ := hb i hi (by omega)
      obtain ⟨xs, hlen, hxs⟩ := ih (step i) (by omega) hle (by omega)
      refine ⟨i :: xs, by simp only [List.length_cons]; omega, ?_⟩
      intro ys
      cases ys <;> simp [Follows, he, hlt, hle, hxs]

/-- Lemma 3.10, Claims 1–2 (p. 37). There is a unique list of at most n cuts.
Its length is ℓ + 1 in Definition 3.9. At n = 1 the list is [1]. -/
theorem nodeCutSeqs_singleton {n : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hn : 1 ≤ n) (hp : ValidThrough U p n) (hs : Saturated U p) :
    ∃ xs : List ℕ, xs.length ≤ n ∧ nodeCutSeqs U p hs = {xs} := by
  obtain ⟨xs, hlen, hxs⟩ :=
    unique_tail (nextCut U p hs) (bounds hp hs) (n - 1) 1 le_rfl hn le_rfl
  refine ⟨xs, by omega, ?_⟩
  ext ys
  exact hxs ys

/-- Lemma 3.10, Claim 1. -/
theorem nodeCutSeqs_nonempty {n : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hn : 1 ≤ n) (hp : ValidThrough U p n) (hs : Saturated U p) :
    (nodeCutSeqs U p hs).Nonempty := by
  obtain ⟨xs, _, he⟩ := nodeCutSeqs_singleton hn hp hs
  rw [he]
  exact ⟨xs, rfl⟩

/-- Lemma 3.10, Claim 2. -/
theorem nodeCutSeqs_ncard {n : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hn : 1 ≤ n) (hp : ValidThrough U p n) (hs : Saturated U p) :
    (nodeCutSeqs U p hs).ncard = 1 := by
  obtain ⟨xs, _, he⟩ := nodeCutSeqs_singleton hn hp hs
  rw [he, Set.ncard_singleton]

/-- Uniqueness for two lists satisfying Definition 3.9. The initial cut counts
towards the length. See `block_cuts_unique` for Lemma 3.15, Claim 4. -/
theorem cut_lengths_and_entries {n : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hn : 1 ≤ n) (hp : ValidThrough U p n) (hs : Saturated U p)
    {xs ys : List ℕ} (hx : xs ∈ nodeCutSeqs U p hs) (hy : ys ∈ nodeCutSeqs U p hs) :
    xs.length = ys.length ∧ ∀ i : ℕ, xs[i]? = ys[i]? := by
  obtain ⟨zs, _, he⟩ := nodeCutSeqs_singleton hn hp hs
  rw [he, Set.mem_singleton_iff] at hx hy
  rw [hx, hy]
  exact ⟨rfl, fun _ => rfl⟩

/-- Endpoint conditions from Definition 3.11(3)(a)–(c). The first edge of the
block has manuscript index `r_ν = x.val + 1`. In (c), `IsNode U p x v` fixes the
occurrence and `t = v.val + 1` fixes the endpoint. Uniqueness uses these conditions
without the additional containment test in Definition 2.40, Item 1(b). -/
def BlockStep {n : ℕ} (U : Word n) (p : Fin n → Fin n) (x : Fin n) (t : ℕ) : Prop :=
  (IsHorizontal U x ∧ (U x).grade = 0 ∧ t = x.val + 1) ∨
  (¬ IsHorizontal U x ∧ (p x).val = 0 ∧ t = x.val + 1) ∨
  (∃ v, IsNode U p x v ∧ t = v.val + 1)

/-- Increasing lists from a specified cut to the end, with the block
endpoints of Definition 3.11(3). A full list starts at cut 1. -/
inductive BlockSteps {n : ℕ} (U : Word n) (p : Fin n → Fin n) : ℕ → List ℕ → Prop
  | last : BlockSteps U p n [n]
  | cons {x : Fin n} {t : ℕ} {xs : List ℕ} (hi : 1 ≤ x.val)
      (hlt : x.val < t) (hle : t ≤ n) (hb : BlockStep U p x t)
      (tail : BlockSteps U p t xs) : BlockSteps U p x.val (x.val :: xs)

private theorem nextCut_of_block {n t : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hp : ValidThrough U p n) (hs : Saturated U p) {x : Fin n} (hi : 1 ≤ x.val)
    (hb : BlockStep U p x t) : nextCut U p hs x.val = t := by
  simp only [nextCut, dite_eq_left (And.intro hi x.isLt), Fin.eta]
  rcases hb with ⟨_, hz, rfl⟩ | ⟨hv, _, rfl⟩ | ⟨v, hv, rfl⟩
  · simp [hz]
  · simp [hv]
  · have hh := hv.start_horizontal
    have hg := hv.grade_pos hp
    rw [dite_eq_left ⟨hh, hg⟩]
    exact congrArg (fun y : Fin n => y.val + 1)
      ((nodeEnding_spec U p x hh (hs x hi hh hg) hg).end_unique hv)

theorem BlockSteps.follows {n i : ℕ} {U : Word n} {p : Fin n → Fin n}
    {xs : List ℕ} (h : BlockSteps U p i xs) (hp : ValidThrough U p n)
    (hs : Saturated U p) : Follows n (nextCut U p hs) i xs := by
  induction h with
  | last => simp [Follows]
  | @cons x t xs hi hlt hle hb _ ih =>
    rw [Follows, ite_eq_right x.isLt.ne, nextCut_of_block hp hs hi hb]
    exact ⟨rfl, hlt, hle, ih⟩

/-- Lemma 3.15, Claim 4(a)–(c). The three block types force the same
cuts, including the one-cut list. Equality of lists gives all indexed equalities. -/
theorem block_cuts_unique {n : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hn : 1 ≤ n) (hp : ValidThrough U p n) (hs : Saturated U p)
    {xs ys : List ℕ} (hx : xs ∈ nodeCutSeqs U p hs) (hy : BlockSteps U p 1 ys) :
    xs = ys := by
  have hy' : ys ∈ nodeCutSeqs U p hs := hy.follows hp hs
  obtain ⟨zs, _, he⟩ := nodeCutSeqs_singleton hn hp hs
  rw [he, Set.mem_singleton_iff] at hx hy'
  exact hx.trans hy'.symm

private theorem final_cut_bounds {n i : ℕ} {step : ℕ → ℕ} (xs : List ℕ)
    {a : ℕ} (ha : 1 ≤ a) (hf : Follows n step a (xs ++ [i, n])) :
    1 ≤ i ∧ i < n := by
  induction xs generalizing a with
  | nil =>
    change Follows n step a [i, n] at hf
    rw [Follows] at hf
    obtain ⟨rfl, h⟩ := hf
    split at h
    · cases h
    · exact ⟨ha, lt_of_lt_of_le h.1 h.2.1⟩
  | cons x xs ih =>
    change Follows n step a (x :: (xs ++ [i, n])) at hf
    rw [Follows] at hf
    obtain ⟨_, h⟩ := hf
    split at h
    · have hlen := congrArg List.length h
      simp at hlen
    · exact ih (le_trans ha (Nat.le_of_lt h.1)) h.2.2

/-- Lemma 3.34, Claim 2(a). The prefix ends at the penultimate cut. -/
theorem prefix_length_pos {n i : ℕ} {U : Word n} {p : Fin n → Fin n}
    {hs : Saturated U p} {xs : List ℕ} (h : xs ++ [i, n] ∈ nodeCutSeqs U p hs) :
    0 < i :=
  (final_cut_bounds (n := n) (i := i) (step := nextCut U p hs) xs (a := 1) le_rfl h).1

/-- Lemma 3.34, Claim 2(b). Strict increase makes the final block nonempty. -/
theorem last_block_length_pos {n i : ℕ} {U : Word n} {p : Fin n → Fin n}
    {hs : Saturated U p} {xs : List ℕ} (h : xs ++ [i, n] ∈ nodeCutSeqs U p hs) :
    0 < n - i :=
  Nat.sub_pos_of_lt
    (final_cut_bounds (n := n) (i := i) (step := nextCut U p hs) xs (a := 1) le_rfl h).2

/-- Lemma 3.13. At boundary i every nonroot horizontal occurrence in the prefix
has received its full grade. This is zero debt in Definition 2.34. -/
def DebtFreeAt {n : ℕ} (U : Word n) (p : Fin n → Fin n) (i : ℕ) : Prop :=
  ∀ y : Fin n, 1 ≤ y.val → y.val < i → IsHorizontal U y → load U p i y = (U y).grade

/-- Definition 2.40(1)(b). The interval [x,v] is a nonroot node. Any nonroot
node containing it has the same two endpoints. Occurrences distinguish repeated
letters of the word. -/
def RootChild {n : ℕ} (U : Word n) (p : Fin n → Fin n) (x v : Fin n) : Prop :=
  1 ≤ x.val ∧ IsNode U p x v ∧
    ∀ z w : Fin n, 1 ≤ z.val → IsNode U p z w →
      nodeOccurrences x v ⊆ nodeOccurrences z w → z = x ∧ w = v

/-- The alternatives (a), (b) and (c) of Definition 3.11(3), in order. -/
inductive BlockKind where
  | horizontal
  | vertical
  | child

/-- Definition 3.11(3) with the child condition of Definition 2.40(1)(b).
The first edge of the block is numbered x.val + 1 and the right cut is t. -/
def BlockCase {n : ℕ} (U : Word n) (p : Fin n → Fin n) (x : Fin n) (t : ℕ) :
    BlockKind → Prop
  | .horizontal => IsHorizontal U x ∧ (U x).grade = 0 ∧ t = x.val + 1
  | .vertical => ¬ IsHorizontal U x ∧ (p x).val = 0 ∧ t = x.val + 1
  | .child => ∃ v, RootChild U p x v ∧ t = v.val + 1

section
variable {n : ℕ} {U : Word n} {p : Fin n → Fin n} {x v : Fin n} {t : ℕ}

private theorem child_at_cut (hp : ValidThrough U p n) (hx : 1 ≤ x.val)
    (hd : DebtFreeAt U p x.val) (hn : IsNode U p x v) : RootChild U p x v := by
  refine ⟨hx, hn, ?_⟩
  intro z w hz hw hsub
  have hxv : x ∈ nodeOccurrences x v :=
    mem_nodeOccurrences.mpr ⟨le_rfl, (hn.start_lt_end hp).le⟩
  obtain ⟨hzx, hxw⟩ := mem_nodeOccurrences.mp (hsub hxv)
  have he : z = x := by
    apply Fin.ext
    by_contra hne
    exact (hw.load_lt_before_end hp hxw).ne
      (hd z hz (lt_of_le_of_ne hzx hne) hw.start_horizontal)
  subst z
  exact ⟨rfl, hw.end_unique hn⟩

private theorem case_kind (hp : ValidThrough U p n) {k : BlockKind}
    (hk : BlockCase U p x t k) :
    k = if IsHorizontal U x then
          if (U x).grade = 0 then BlockKind.horizontal else BlockKind.child
        else BlockKind.vertical := by
  cases k with
  | horizontal =>
    obtain ⟨hh, hg, _⟩ := hk
    rw [ite_eq_left hh, ite_eq_left hg]
  | vertical =>
    obtain ⟨hv, _, _⟩ := hk
    rw [ite_eq_right hv]
  | child =>
    obtain ⟨_, ⟨_, hn, _⟩, _⟩ := hk
    rw [ite_eq_left hn.start_horizontal, ite_eq_right (hn.grade_pos hp).ne']

private theorem next_block (hp : ValidThrough U p n) (hs : Saturated U p)
    (hx : 1 ≤ x.val) (hd : DebtFreeAt U p x.val) :
    ∃! k, BlockCase U p x (nextCut U p hs x.val) k := by
  suffices h : ∃ k, BlockCase U p x (nextCut U p hs x.val) k by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk, fun l hl => (case_kind hp hl).trans (case_kind hp hk).symm⟩
  simp only [nextCut, dite_eq_left (And.intro hx x.isLt), Fin.eta]
  by_cases h : IsHorizontal U x ∧ 0 < (U x).grade
  · rw [dite_eq_left h]
    have hn := nodeEnding_spec U p x h.1 (hs x hx h.1 h.2) h.2
    exact ⟨.child, _, child_at_cut hp hx hd hn, rfl⟩
  · rw [dite_eq_right h]
    by_cases hh : IsHorizontal U x
    · have hng : ¬ 0 < (U x).grade := fun hg => h ⟨hh, hg⟩
      have hz : (U x).grade = 0 := by omega
      exact ⟨.horizontal, hh, hz, rfl⟩
    · obtain ⟨hy, hlt, hcap, _⟩ := hp x x.isLt hh
      have hroot : (p x).val = 0 := by
        by_contra hne
        exact hcap.ne (hd (p x) (Nat.pos_of_ne_zero hne) hlt hy)
      exact ⟨.vertical, hh, hroot, rfl⟩

private theorem case_step {k : BlockKind} (hk : BlockCase U p x t k) :
    BlockStep U p x t := by
  cases k with
  | horizontal => exact Or.inl hk
  | vertical => exact Or.inr (Or.inl hk)
  | child =>
    obtain ⟨w, hc, he⟩ := hk
    exact Or.inr (Or.inr ⟨w, hc.2.1, he⟩)

private theorem debt_free_after_block (hp : ValidThrough U p n) (hd : DebtFreeAt U p x.val)
    (hlt : x.val < t) (hle : t ≤ n) (hb : BlockStep U p x t) : DebtFreeAt U p t := by
  intro y hy hyt hh
  refine le_antisymm (load_le_grade U p hp hle y) ?_
  by_cases hyx : y.val < x.val
  · exact (hd y hy hyx hh).symm.le.trans (load_mono U p hlt.le y)
  rcases hb with ⟨_, hg, he⟩ | ⟨hv, _, he⟩ | ⟨w, hn, he⟩
  · have ey : y = x := Fin.ext (by omega)
    subst y
    rw [hg]
    exact Nat.zero_le _
  · have ey : y = x := Fin.ext (by omega)
    subst y
    exact (hv hh).elim
  · subst t
    by_cases ey : y = x
    · subst y
      exact hn.load_at_end.symm.le
    · have hxy : x.val < y.val := lt_of_le_of_ne (Nat.le_of_not_lt hyx)
        (fun h => ey (Fin.ext h.symm))
      exact (hn.interior_saturated hp hh hxy (by omega)).symm.le.trans
        (load_mono U p (Nat.le_succ w.val) y)

private theorem follows_blocks (hp : ValidThrough U p n) (hs : Saturated U p)
    {i : ℕ} {xs : List ℕ} (hi : 1 ≤ i) (hd : DebtFreeAt U p i)
    (hf : Follows n (nextCut U p hs) i xs) :
    BlockSteps U p i xs ∧ ∀ j ∈ xs, 1 ≤ j ∧ DebtFreeAt U p j := by
  induction xs generalizing i with
  | nil => simp [Follows] at hf
  | cons j xs ih =>
    rw [Follows] at hf
    obtain ⟨hj, ht⟩ := hf
    subst j
    by_cases he : i = n
    · rw [ite_eq_left he] at ht
      subst i
      subst xs
      refine ⟨.last, ?_⟩
      intro j hj
      have hjn : j = n := by simpa using hj
      subst j
      exact ⟨hi, hd⟩
    · rw [ite_eq_right he] at ht
      obtain ⟨hlt, hle, htail⟩ := ht
      let a : Fin n := ⟨i, lt_of_lt_of_le hlt hle⟩
      obtain ⟨k, hk, _⟩ := next_block (x := a) hp hs hi hd
      have hb := case_step hk
      have hd' := debt_free_after_block (x := a) hp hd hlt hle hb
      obtain ⟨hsteps, hall⟩ := ih (hi.trans hlt.le) hd' htail
      refine ⟨BlockSteps.cons (x := a) hi hlt hle hb hsteps, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact ⟨hi, hd⟩
      · exact hall j hm

/-- Lemma 3.13. The load equals the grade of every nonroot horizontal
occurrence at every cut that contains it, including the final cut. -/
theorem cut_debts (hp : ValidThrough U p n) {hs : Saturated U p}
    {xs : List ℕ} (hx : xs ∈ nodeCutSeqs U p hs) :
    ∀ i ∈ xs, DebtFreeAt U p i := by
  have hd : DebtFreeAt U p 1 := by intro y hy hlt _; omega
  intro i hi
  exact ((follows_blocks hp hs (i := 1) (xs := xs) le_rfl hd hx).2 i hi).2

/-- Lemma 3.14, Claims 1–2. The canonical cuts form a block sequence.
Each nonterminal cut x.val has exactly one of the three types, including
the root ownership in (b) and the full child condition in (c). -/
theorem cut_blocks (hp : ValidThrough U p n) {hs : Saturated U p}
    {xs : List ℕ} (hx : xs ∈ nodeCutSeqs U p hs) :
    BlockSteps U p 1 xs ∧ ∀ x : Fin n, x.val ∈ xs →
      ∃! k, BlockCase U p x (nextCut U p hs x.val) k := by
  have hd : DebtFreeAt U p 1 := by intro y hy hlt _; omega
  obtain ⟨hsteps, hall⟩ := follows_blocks hp hs (i := 1) (xs := xs) le_rfl hd hx
  exact ⟨hsteps, fun x h => next_block (x := x) hp hs (hall x.val h).1 (hall x.val h).2⟩

end

end KroneckerAlgebraic.NodeCuts
