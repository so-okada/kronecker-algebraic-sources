import KroneckerAlgebraic.CycleCounting
import KroneckerAlgebraic.NodeCuts
import KroneckerPaperConnected

/-!
# Root debt and node cuts (Definitions 2.36 and 3.1, Lemmas 3.2 and 3.10)

Use the precursor and indexed trace of the continuity project. At prefix k,
`trace_counts` splits each horizontal grade into its assigned load and its
outstanding debt. We extend the execution argument of `KroneckerPaperConnected`
and `KroneckerComponentRoots.node_root_component` to a root that stays open.
Occurrence i represents edge i + 1. The comparison fixes the entire colored walk.
-/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.RootDebt
open KroneckerStack KroneckerShadow KroneckerPredecessor
open KroneckerComponent KroneckerComponentRoots KroneckerPaperTraceBridge
open KroneckerPaperConnected KroneckerPaperExecutionTrace
open KroneckerCompatibility (PositiveH debt walk balance_step)

/-- Definition 2.36(1)(c). Grade equals load plus outstanding debt.
This form avoids subtraction in the natural numbers. -/
def FinalDebts {n : ℕ} (U : Word n) (p : Fin n → Fin n) (j : ℕ) : Prop :=
  ∀ x : Fin n, IsHorizontal U x →
    load U p n x + (if x.val = 0 then j else 0) = (U x).grade

/-- Definition 2.36(1)(d), including vertical edges assigned to the open root. -/
def VerticalBalances {n : ℕ} (U : Word n) (p : Fin n → Fin n) : Prop :=
  ∀ v : Fin n, ¬ IsHorizontal U v → baseline U (p v) ≤ balance U (v.val + 1)

/-- Definition 2.36(1)(a)–(e) on the first n occurrences, with integer d.
The palette bound belongs to the ambient colored word. -/
def PositivePath (E : ℕ → Edge) (n j : ℕ) (d : ℤ) : Prop :=
  0 < n ∧ 0 < j ∧ PositiveH E 0 ∧
    ∃ p : Fin n → Fin n, ValidThrough (sample E n) p n ∧
      FinalDebts (sample E n) p j ∧ VerticalBalances (sample E n) p ∧
      balance (sample E n) n - 1 = d

variable {E : ℕ → Edge} {n j m : ℕ} {d : ℤ} {f : ℕ → List Entry} {p : Fin n → Fin n}

private theorem terminal_iff (hn : 0 < n) (hj : 0 < j) (he : PositiveH E 0)
    (ht : RawTrace E n f) (hf : FollowsTrace E p f) :
    FinalDebts (sample E n) p j ↔ f n = [⟨0, j⟩] := by
  constructor
  · intro hd
    have hroot : IsHorizontal (sample E n) ⟨0, hn⟩ := by
      obtain ⟨g, _, h⟩ := he
      simp [IsHorizontal, sample, h]
    have hc := trace_counts ht hf le_rfl ⟨0, hn⟩
    have hz := hd _ hroot
    simp only [capacity, hn, hroot, and_self, ↓reduceIte] at hc hz
    have hrem : remaining (f n) 0 = j := Nat.add_left_cancel (hc.trans hz.symm)
    have horigin (x : Entry) (hx : x ∈ f n) : x.origin = 0 := by
      have hxlt := (trace_order ht le_rfl).1 x hx
      obtain ⟨hxpos, g, _, hg⟩ := floors_member (trace_invariants ht le_rfl).1 hx
      have ha := trace_entry_account ht hf le_rfl hx hxlt
      have hh : IsHorizontal (sample E n) ⟨x.origin, hxlt⟩ := by
        simp [IsHorizontal, sample, hg]
      have hb := hd _ hh
      by_contra h
      simp only [sample, h, ↓reduceIte, add_zero] at hb
      omega
    have ho := (trace_order ht le_rfl).2
    cases hfn : f n with
    | nil => simp [hfn, remaining] at hrem; omega
    | cons x xs =>
      have hx : x ∈ f n := by simp [hfn]
      have h0 := horigin x hx
      have heq := remaining_member ho hx
      rw [h0, hrem] at heq
      have hnil : xs = [] := by
        rw [hfn] at ho
        cases xs with
        | nil => rfl
        | cons y ys =>
          have hy := horigin y (by simp [hfn])
          have hlt := (List.pairwise_cons.mp ho).1 y (by simp)
          omega
      rw [hnil, heq, ← h0]
  · intro hlast x hx
    have hc := trace_counts ht hf le_rfl x
    simpa [hlast, remaining, capacity, x.isLt, hx, eq_comm] using hc

private theorem first_state (hn : 0 < n) (ht : RawTrace E n f) {g : ℕ}
    (he : E 0 = .H (g+1)) :
    eraseState E 1 (f 1) = ⟨1, [⟨g+1, 1⟩]⟩ := by
  apply initial_state he
  have hs := ht.2 0 hn
  rw [ht.1] at hs
  change RawStep E 0 [] (f 1) at hs
  generalize hy : f 1 = ys at hs ⊢
  cases hs with
  | hz h => rw [he] at h; cases h
  | hp h => rw [he] at h; cases h; rfl

private theorem guards_of_balances (ht : RawTrace E n f) (hf : FollowsTrace E p f)
    (hb : VerticalBalances (sample E n) p) (hlast : f n = [⟨0, j⟩]) :
    Guarded E n f := by
  have hactive := ((trace_invariants ht le_rfl).2.2 0).mp
    ⟨⟨0,j⟩, by simp [hlast], rfl⟩
  intro k hk hkn
  have hne : f k ≠ [] := by
    have hop : KroneckerShadow.Open E 0 k :=
      ⟨hk, hactive.2.1, fun i hi hik => hactive.2.2 i hi (by omega)⟩
    obtain ⟨x, hx, _⟩ := ((trace_invariants ht hkn.le).2.2 0).mpr hop
    intro h
    simp [h] at hx
  apply raw_step_correct (ht.2 k hkn) hne
  rintro x xs hxs ⟨g, hg⟩
  have hv : ¬ IsHorizontal (sample E n) ⟨k, hkn⟩ := by
    simp [IsHorizontal, sample, hg]
  have hbound := hb _ hv
  unfold baseline at hbound
  rw [finite_balance_eq (by omega), finite_balance_eq (by simp; omega)] at hbound
  rw [follows_head hf hkn hv hxs]
  exact hbound

private theorem balances_of_guards (ht : RawTrace E n f) (hf : FollowsTrace E p f)
    (hg : Guarded E n f) : VerticalBalances (sample E n) p := by
  intro v hv
  obtain ⟨x, xs, hxs, he⟩ := hf v hv
  have hprior := (followsTrace_valid ht hf v v.isLt hv).2.1
  have hs := hg v.val (by omega) v.isLt
  unfold baseline
  rw [finite_balance_eq (by omega), finite_balance_eq (by omega), ← he]
  cases h : E v.val with
  | H g => simp [IsHorizontal, sample, h] at hv
  | V g =>
    rw [balance_step E v.val, h]
    rw [hxs, h] at hs
    have hbound := vertical_step_bound (by simpa [eraseState] using hs)
    simpa [Edge.credit, sub_eq_add_neg] using hbound

private theorem open_prefixes {g c : ℕ} (hn : 0 < n) (he : E 0 = .H (g+1))
    (hj : 0 < j)
    (hex : execute (segment E 1 (n-1)) ⟨1,[⟨g+1,1⟩]⟩ = some ⟨(c:ℤ)+1,[⟨j,1⟩]⟩) :
    ∀ k, 0 < k → k ≤ n → 0 < debt E k := by
  have hfirst : debt E 1 = ((g+1:ℕ):ℤ) := by simp [debt, walk, he, Edge.debtChange]
  have hinit : debtTotal ⟨1,[⟨g+1,1⟩]⟩ = ((g+1:ℕ):ℤ) := by simp [debtTotal]
  intro k hk hkn
  have hk' : 1 + (k-1) = k := by omega
  by_cases h : k = n
  · subst k
    have hd := execute_debt hex
    rw [segment_debt, hk', hfirst, hinit] at hd
    simp only [debtTotal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hd
    omega
  have hsplit := segment_append E 1 (k-1) (n-k)
  rw [show k-1+(n-k)=n-1 by omega, hk'] at hsplit
  rw [hsplit, execute_append] at hex
  cases hs : execute (segment E 1 (k-1)) ⟨1,[⟨g+1,1⟩]⟩ with
  | none => simp [hs] at hex
  | some u =>
    have htail : execute (segment E k (n-k)) u = some ⟨(c:ℤ)+1,[⟨j,1⟩]⟩ := by
      simpa [hs] using hex
    have hp : PositiveDebts u := execute_positive_debts (by simp [PositiveDebts]) hs
    have hmass := debt_total_positive hp (execution_segment_nonempty (by omega) htail)
    have hd := execute_debt hs
    rw [segment_debt, hk', hfirst, hinit] at hd
    omega

private theorem partial_to_path {c : ℕ} (h : Partial m (wordList E n) j c) :
    PositivePath E n j c := by
  obtain ⟨hj, _, g, rest, hg, hw, hex⟩ := h
  have hn : 0 < n := by
    by_contra! h
    simp [wordList, show n = 0 by omega] at hw
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  rw [wordList, orderedList_eq_segment, segment_head E hn] at hw
  obtain ⟨he, hr⟩ := List.cons.inj hw
  rw [← hr] at hex
  have hpos := open_prefixes hn he hj hex
  obtain ⟨f, ht⟩ := trace_exists E n (by
    intro k hk hv
    by_cases hz : k = 0
    · subst k
      obtain ⟨a, ha⟩ := hv
      rw [he] at ha
      cases ha
    · exact hpos k (by omega) hk.le)
  have hstart := first_state hn ht he
  rw [← hstart] at hex
  obtain ⟨hend, hguard⟩ := execution_gives_guards ht 1 (n-1) (by omega) hex
  rw [show 1 + (n-1) = n by omega] at hend hguard
  have hfirst : PositiveH E 0 := ⟨g+1, by omega, he⟩
  have hop : KroneckerShadow.Open E 0 n := by
    refine ⟨hn, hfirst, ?_⟩
    intro i hi hin
    simpa [debt, walk] using hpos i hi hin
  obtain ⟨x, hx, hx0⟩ := ((trace_invariants ht le_rfl).2.2 0).mpr hop
  have hlast : f n = [⟨0, j⟩] := by
    have hl := congrArg (fun s : State => s.stack.length) hend
    have hlen : (f n).length = 1 := by simpa [eraseState] using hl.symm
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
    rw [hy] at hx hend ⊢
    obtain rfl := List.mem_singleton.mp hx
    have hdebt : j = x.debt := by
      simpa [eraseState] using congrArg (fun s : State => s.stack.map KroneckerStack.Node.debt) hend
    rw [← hx0, hdebt]
  obtain ⟨p, hf⟩ := followsTrace_exists ht
  refine ⟨hn, hj, hfirst, p, followsTrace_valid ht hf,
    (terminal_iff hn hj hfirst ht hf).mpr hlast, balances_of_guards ht hf hguard, ?_⟩
  rw [finite_balance_eq le_rfl]
  have hb : (c : ℤ) + 1 = KroneckerCompatibility.balance E n :=
    congrArg State.balance hend
  omega

private theorem path_to_partial (hlegal : ∀ e ∈ wordList E n, e.grade ≤ m)
    (h : PositivePath E n j d) : 0 ≤ d ∧ Partial m (wordList E n) j d.toNat := by
  obtain ⟨hn, hj, he, p, hp, hd, hb, hfin⟩ := h
  obtain ⟨f, ht, hf⟩ := valid_has_trace hp
  have hlast := (terminal_iff hn hj he ht hf).mp hd
  have hg := guards_of_balances ht hf hb hlast
  obtain ⟨g, hgp, he⟩ := he
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hgp.ne'
  have hstart := first_state hn ht he
  have hfirst : KroneckerCompatibility.balance E 1 = 1 := congrArg State.balance hstart
  have hex := execute_segment E (fun k => eraseState E k (f k)) 1 (n-1)
    (by intro k hk hk'; exact hg k hk (by omega))
  rw [show 1 + (n-1) = n by omega, hstart, hlast] at hex
  rw [finite_balance_eq le_rfl] at hfin
  have hbound : 1 ≤ KroneckerCompatibility.balance E n := by
    have aux (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
        Ordered (eraseState E k (f k)) ∧ Bounded (eraseState E k (f k)) := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases h : k = 0
        · subst k
          rw [hstart]
          simp [Ordered, Bounded]
        obtain ⟨ho, hb'⟩ := ih (by omega) (by omega)
        have hs := step_invariants ho hb' (hg k (by omega) (by omega))
        exact ⟨hs.1, hs.2.1⟩
    have hbn := (aux n hn le_rfl).2
    exact hbn ⟨j,1⟩ (by simp [eraseState, hlast, hfirst])
  refine ⟨by omega, hj, hlegal, g+1, segment E 1 (n-1), by omega, ?_, ?_⟩
  · rw [wordList, orderedList_eq_segment, segment_head E hn, he]
  · have hd' : (d.toNat : ℤ) + 1 = KroneckerCompatibility.balance E n := by omega
    rw [hd']
    simpa [eraseState, hfirst] using hex

/-- Definition 2.36(1) is equivalent to the stack predicate. The inequality
rules out negative relative balance before conversion to a natural number. -/
theorem positivePath_iff_partial (hlegal : ∀ e ∈ wordList E n, e.grade ≤ m) :
    PositivePath E n j d ↔ 0 ≤ d ∧ Partial m (wordList E n) j d.toNat := by
  refine ⟨path_to_partial hlegal, ?_⟩
  rintro ⟨hd, h⟩
  simpa only [Int.toNat_of_nonneg hd] using partial_to_path h

/-- The two cases of Definition 2.36, expressed using occurrences and integer balance. -/
def Path (E : ℕ → Edge) (n j : ℕ) (d : ℤ) : Prop :=
  if j = 0 then 0 ≤ d ∧ KroneckerPaperConnected.Connected E n ∧
    balance (sample E n) n - 1 = d
  else PositivePath E n j d

/-- Read the graded letters of a colored word in order. Only indices less
than the length are used in the comparison. -/
def edges (w : List (ColoredEdge m)) (k : ℕ) : Edge :=
  (w.map ColoredEdge.edge)[k]?.getD (.H 0)

private theorem read_edges {w : List (ColoredEdge m)} (hw : w.length = n) :
    wordList (edges w) n = w.map ColoredEdge.edge := by
  subst n
  apply List.ext_getElem
  · simp [wordList]
  · intro i hi hi'
    simp [wordList, edges, List.getElem?_eq_getElem hi']

/-- Definition 2.36 and Lemma 2.37, Claim 2(a). The occurrence conditions
force nonnegative d and characterize the predicate used by the counting series. -/
theorem path_iff {w : List (ColoredEdge m)} (hw : w.length = n) :
    Path (edges w) n j d ↔ 0 ≤ d ∧ IsRDebtColGrPath m j d.toNat w := by
  have hlegal : ∀ e ∈ wordList (edges w) n, e.grade ≤ m := by
    rw [read_edges hw]
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact a.legal
  unfold Path IsRDebtColGrPath
  split
  · rw [← read_edges hw, ← connected_surplus_iff hlegal, finite_balance_eq le_rfl]
    constructor
    · rintro ⟨hd, hc, hb⟩
      exact ⟨hd, hc, by omega⟩
    · rintro ⟨hd, hc, hb⟩
      exact ⟨hd, hc, by omega⟩
  · rw [← read_edges hw, positivePath_iff_partial hlegal]

/-- Lemma 2.37, Claims 2(a) and 2(b), with integer d. -/
theorem balance_bounds {w : List (ColoredEdge m)} (hw : w.length = n)
    (h : Path (edges w) n j d) : 0 ≤ d ∧ d ≤ (n : ℤ) - 1 := by
  obtain ⟨hd, hp⟩ := (path_iff hw).mp h
  have hlt := isRDebtColGrPath_balance_lt_length hp
  omega

/-- Definition 2.36 on a fixed cycle. The identity on colored words preserves
length, endpoints, grades and every color in both directions. -/
def coloredEquiv {L : ℕ} (m j c : ℕ) (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    {w : List (ColoredEdge m) // w.length = n ∧ Walk W a b w ∧ Path (edges w) n j c} ≃
      RDebtColGrPathWords m j c W a b n where
  toFun w := ⟨w.val, w.property.1, w.property.2.1, by
    simpa using ((path_iff w.property.1).mp w.property.2.2).2⟩
  invFun w := ⟨w.val, w.property.1, w.property.2.1, by
    exact (path_iff w.property.1).mpr ⟨by omega, by simpa using w.property.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definition 4.1. The coefficient counts the paths satisfying the
precursor, debt and balance conditions at the prescribed cycle endpoints. -/
theorem count_eq {L : ℕ} (m j c : ℕ) (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    rDebtCount m j W a b n c =
      Nat.card {w : List (ColoredEdge m) // w.length = n ∧ Walk W a b w ∧
        Path (edges w) n j c} :=
  (Nat.card_congr (coloredEquiv m j c W a b n)).symm

/-- Lemma 3.2, Claims 1–2. Positive nonroot horizontal edges exhaust
their grades for both a completed path and a path with positive root debt. -/
theorem precursor_saturated (h : Path E n j d) :
    0 < n ∧ ∃ p : Fin n → Fin n, ValidThrough (sample E n) p n ∧
      NodeCuts.Saturated (sample E n) p := by
  unfold Path at h
  split at h
  · obtain ⟨_, ⟨p, hp, _, x, v, hnode, hx, hv⟩, _⟩ := h
    refine ⟨by omega, p, hp, ?_⟩
    intro y hy hh hg
    obtain ⟨z, hz, _⟩ := hnode.interior_node hp hh (by omega) (by omega) hg
    exact hz.saturated
  · obtain ⟨hn, _, _, p, hp, hd, _, _⟩ := h
    refine ⟨hn, p, hp, ?_⟩
    intro x hx hh _
    simpa [show x.val ≠ 0 by omega] using hd x hh

/-- Lemma 3.10, Claims 1–2, for every colored tuple of Definition 3.1.
The precursor and saturation witnesses come from the path itself. -/
theorem nodeCutSeqs_of_word {L c : ℕ} {W : Fin L → Bool} {a b : Fin L}
    (w : RDebtColGrPathWords m j c W a b n) :
    let U := sample (edges w.val) n
    ∃ p : Fin n → Fin n, ValidThrough U p n ∧ ∃ hs : NodeCuts.Saturated U p,
      (NodeCuts.nodeCutSeqs U p hs).Nonempty ∧ (NodeCuts.nodeCutSeqs U p hs).ncard = 1 := by
  have h := ((coloredEquiv m j c W a b n).symm w).property.2.2
  obtain ⟨hn, p, hp, hs⟩ := precursor_saturated h
  exact ⟨p, hp, hs, NodeCuts.nodeCutSeqs_nonempty hn hp hs, NodeCuts.nodeCutSeqs_ncard hn hp hs⟩

/-- Lemmas 3.13 and 3.14 on the colored walks of Definition 3.1.
The unique sequence includes the initial and final cuts. The root may have
positive or zero debt. Every nonterminal cut has exactly one block type. -/
theorem cut_blocks_of_word {L c : ℕ} {W : Fin L → Bool} {a b : Fin L}
    (w : RDebtColGrPathWords m j c W a b n) :
    let U := sample (edges w.val) n
    ∃ p : Fin n → Fin n, ValidThrough U p n ∧ ∃ hs : NodeCuts.Saturated U p,
      ∃ xs : List ℕ, xs.length ≤ n ∧ NodeCuts.nodeCutSeqs U p hs = {xs} ∧
        (∀ i ∈ xs, NodeCuts.DebtFreeAt U p i) ∧ NodeCuts.BlockSteps U p 1 xs ∧
        ∀ x : Fin n, x.val ∈ xs →
          ∃! k, NodeCuts.BlockCase U p x (NodeCuts.nextCut U p hs x.val) k := by
  have h : Path (edges w.val) n j c :=
    ((coloredEquiv m j c W a b n).symm w).property.2.2
  obtain ⟨hn, p, hp, hs⟩ := precursor_saturated h
  obtain ⟨xs, hlen, he⟩ := NodeCuts.nodeCutSeqs_singleton hn hp hs
  have hx : xs ∈ NodeCuts.nodeCutSeqs (sample (edges w.val) n) p hs := by
    rw [he, Set.mem_singleton_iff]
  exact ⟨p, hp, hs, xs, hlen, he, NodeCuts.cut_debts hp hx, NodeCuts.cut_blocks hp hx⟩

end KroneckerAlgebraic.RootDebt
