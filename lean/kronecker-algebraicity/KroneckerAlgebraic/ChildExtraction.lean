import KroneckerAlgebraic.NodeGrammar
/-! Extraction of completed child words in the decomposition of §3 (Lemmas 3.8 and 3.34). -/
set_option autoImplicit false

namespace KroneckerAlgebraic
open KroneckerStack

/-- While `s.stack` is nonempty, placing the nodes `outer` below `s.stack` does not change a step. -/
theorem step_extend_iff {s v : State} {e : Edge} (hne : s.stack ≠ [])
    (d : ℤ) (outer : List Node) :
    step (extend d outer s) e = some v ↔
      ∃ t, step s e = some t ∧ v = extend d outer t := by
  cases s with
  | mk b st =>
    cases st with
    | nil => contradiction
    | cons n ns =>
      cases e with
      | H g =>
        simp only [step, extend, List.map_cons, List.cons_append]
        by_cases hg : g = 0 <;> simp [hg, shiftNode, add_assoc, add_comm, eq_comm]
      | V g =>
        have hv : (0 < n.debt ∧ n.baseline + d ≤ b + d - (g : ℤ)) ↔
            (0 < n.debt ∧ n.baseline ≤ b - (g : ℤ)) := by omega
        simp only [step, extend, List.map_cons, List.cons_append, shiftNode, hv]
        by_cases h : 0 < n.debt ∧ n.baseline ≤ b - (g : ℤ)
        · by_cases hd : n.debt = 1 <;> simp [h, hd, shiftNode,
            sub_add_eq_add_sub] <;> constructor <;> intro h <;> exact h.symm
        · simp [h]

/-- If `execute es (extend d outer s)` succeeds and ends with at most `outer.length`
open nodes, then an initial segment `pre` of `es` satisfies `execute pre s = some t`
with `t.stack = []`. -/
theorem extract_closed_prefix {es : List Edge} {s v : State}
    (d : ℤ) (outer : List Node)
    (h : execute es (extend d outer s) = some v) (hv : v.stack.length ≤ outer.length) :
    ∃ pre post t, es = pre ++ post ∧ execute pre s = some t ∧
      t.stack = [] ∧ execute post (extend d outer t) = some v := by
  induction es generalizing s with
  | nil =>
    simp only [execute, Option.some.injEq] at h
    have hs : s.stack = [] := by
      have hl := hv
      rw [← h] at hl
      simp [extend] at hl
      exact hl
    exact ⟨[], [], s, rfl, rfl, hs, congrArg some h⟩
  | cons e es ih =>
    by_cases hs : s.stack = []
    · exact ⟨[], e :: es, s, rfl, rfl, hs, h⟩
    · cases he : step (extend d outer s) e with
      | none => simp [execute, he] at h
      | some u =>
        obtain ⟨t, ht, rfl⟩ := (step_extend_iff hs d outer).mp he
        have hr : execute es (extend d outer t) = some v := by
          simpa [execute, he] using h
        obtain ⟨pre, post, w, rfl, hp, hw, hpost⟩ := ih hr
        exact ⟨e :: pre, post, w, rfl, by simp [execute, ht, hp], hw, hpost⟩

/-- A step preserves a common lower bound of `State.balance` and of `Node.baseline`
for every node in `State.stack`. -/
theorem step_lower_bound {s t : State} {e : Edge} {b : ℤ}
    (h : step s e = some t) (hb : b ≤ s.balance)
    (hs : ∀ n ∈ s.stack, b ≤ n.baseline) :
    b ≤ t.balance ∧ ∀ n ∈ t.stack, b ≤ n.baseline := by
  cases s with
  | mk a st =>
    cases st with
    | nil => simp [step] at h
    | cons n ns =>
      dsimp at hb hs
      have hn := hs n (by simp)
      cases e with
      | H g =>
        simp only [step] at h
        cases h
        by_cases hg : g = 0
        · simp only [hg, ↓reduceIte]
          exact ⟨Int.le_add_one hb, hs⟩
        · simp only [hg, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
          exact ⟨Int.le_add_one hb, Int.le_add_one hb, hn, fun x hx => hs x (by simp [hx])⟩
      | V g =>
        simp only [step] at h
        split at h
        next hv =>
          cases h
          constructor
          · exact Int.le_trans hn hv.2
          · by_cases hd : n.debt = 1 <;> simp only [hd, ↓reduceIte]
            · exact fun x hx => hs x (by simp [hx])
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hn
              · exact hs x (by simp [hx])
        next hv => contradiction

theorem execute_lower_bound {es : List Edge} {s t : State} {b : ℤ}
    (h : execute es s = some t) (hb : b ≤ s.balance)
    (hs : ∀ n ∈ s.stack, b ≤ n.baseline) :
    b ≤ t.balance ∧ ∀ n ∈ t.stack, b ≤ n.baseline := by
  induction es generalizing s with
  | nil =>
    simp only [execute, Option.some.injEq] at h
    subst t
    exact ⟨hb, hs⟩
  | cons e es ih =>
    cases he : step s e with
    | none => simp [execute, he] at h
    | some u =>
      obtain ⟨hu, hus⟩ := step_lower_bound he hb hs
      exact ih (by simpa [execute, he] using h) hu hus

/-- If `execute (Edge.H g :: rest) s` succeeds with `0 < g` and ends with at most
`s.stack.length` open nodes, then `Edge.H g :: pre` is connected for an initial segment
`pre` of `rest`. The suffix `post` executes from the balance `s.balance + c + 1`.
The input starts at a specified occurrence of `Edge.H g`. The containment test
in Definition 2.40, Item 1(b), concerns that occurrence in the ambient path. -/
theorem extract_connected_child {m g : ℕ} {rest : List Edge} {s v : State}
    (hg : 0 < g) (hne : s.stack ≠ [])
    (hlegal : ∀ e ∈ Edge.H g :: rest, e.grade ≤ m)
    (h : execute (Edge.H g :: rest) s = some v) (hv : v.stack.length ≤ s.stack.length) :
    ∃ pre post c, rest = pre ++ post ∧ Connected m (Edge.H g :: pre) c ∧
      execute post ⟨s.balance + (c : ℤ) + 1, s.stack⟩ = some v := by
  have he : step s (.H g) = some (extend s.balance s.stack ⟨1, [⟨g, 1⟩]⟩) := by
    cases s with
    | mk b st =>
      cases st with
      | nil => contradiction
      | cons n ns => simp [step, extend, shiftNode, show g ≠ 0 by omega, add_comm]
  have hr : execute rest (extend s.balance s.stack ⟨1, [⟨g, 1⟩]⟩) = some v := by
    simpa [execute, he] using h
  obtain ⟨pre, post, t, hsplit, ht, hts, hpost⟩ :=
    extract_closed_prefix s.balance s.stack hr hv
  have hb : 1 ≤ t.balance :=
    (execute_lower_bound ht (by exact le_rfl) (by simp)).1
  let c := (t.balance - 1).toNat
  have hc : t.balance = (c : ℤ) + 1 := by dsimp [c]; omega
  have hstate : t = ⟨(c : ℤ) + 1, []⟩ := by cases t; simp_all
  refine ⟨pre, post, c, hsplit, ?_, ?_⟩
  · apply node_connected
    · refine ⟨g - 1, pre, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hg]
      · simpa [Nat.sub_add_cancel hg, hstate] using ht
    · intro e he
      apply hlegal e
      rw [hsplit]
      simp only [List.mem_cons, List.mem_append] at he ⊢
      tauto
  · simpa [hstate, extend, add_comm, add_left_comm, add_assoc] using hpost

/-- A connected word cannot be a proper prefix of another connected word. -/
theorem connected_append_suffix_eq_nil {m c d : ℕ} {xs ys : List Edge}
    (hx : Connected m xs c) (hy : Connected m (xs ++ ys) d) : ys = [] := by
  obtain ⟨g, rest, rfl, hr⟩ := connected_node hx
  obtain ⟨g', rest', heq, hr'⟩ := connected_node hy
  simp only [List.cons_append, List.cons.injEq, Edge.H.injEq] at heq
  have hg : g' = g := by omega
  subst g'
  rw [← heq.2, execute_append, hr] at hr'
  cases ys with
  | nil => rfl
  | cons e es => simp [execute, step] at hr'

/-- A word has at most one connected prefix, including its surplus. -/
theorem connected_prefix_unique {m c d : ℕ} {xs ys tail₁ tail₂ : List Edge}
    (hx : Connected m xs c) (hy : Connected m ys d)
    (hword : xs ++ tail₁ = ys ++ tail₂) :
    xs = ys ∧ tail₁ = tail₂ ∧ c = d := by
  have hxy : xs = ys := by
    rcases List.append_eq_append_iff.mp hword with ⟨zs, rfl, hz⟩ | ⟨zs, rfl, hz⟩
    · rw [connected_append_suffix_eq_nil hx hy, List.append_nil]
    · rw [connected_append_suffix_eq_nil hy hx, List.append_nil]
  subst ys
  refine ⟨rfl, List.append_cancel_left hword, ?_⟩
  exact Option.some.inj (hx.symm.trans hy)

/-- Child extraction preserves the actual colors by cutting the original list.
For Lemma 3.8, the stack formulation supplies connectivity and a natural-number
surplus together. The geometric restriction identities and precursor transport
are stated separately in manuscript Lemmas 3.6 and 3.7. -/
theorem extract_colored_child {m g : ℕ} {root : ColoredEdge m}
    {rest : List (ColoredEdge m)} {s v : State}
    (hroot : root.edge = Edge.H g) (hg : 0 < g) (hne : s.stack ≠ [])
    (h : execute ((root :: rest).map ColoredEdge.edge) s = some v)
    (hv : v.stack.length ≤ s.stack.length) :
    ∃ pre post c, rest = pre ++ post ∧
      Connected m ((root :: pre).map ColoredEdge.edge) c ∧
      execute (post.map ColoredEdge.edge)
        ⟨s.balance + (c : ℤ) + 1, s.stack⟩ = some v := by
  have hlegal : ∀ e ∈ (root :: rest).map ColoredEdge.edge, e.grade ≤ m := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact a.legal
  simp only [List.map_cons, hroot] at hlegal h
  obtain ⟨pre, post, c, hsplit, hc, hp⟩ := extract_connected_child hg hne hlegal h hv
  obtain ⟨pre', post', hsplit', hpre, hpost⟩ := List.map_eq_append_iff.mp hsplit
  refine ⟨pre', post', c, hsplit', ?_, ?_⟩
  · simpa only [List.map_cons, hroot, hpre] using hc
  · simpa only [hpost] using hp

/-- The cut is unique on colored words, even though erasing colors is not injective. -/
theorem colored_connected_prefix_unique {m c d : ℕ}
    {xs ys tail₁ tail₂ : List (ColoredEdge m)}
    (hx : Connected m (xs.map ColoredEdge.edge) c)
    (hy : Connected m (ys.map ColoredEdge.edge) d)
    (hword : xs ++ tail₁ = ys ++ tail₂) :
    xs = ys ∧ tail₁ = tail₂ ∧ c = d := by
  have hm := congrArg (List.map ColoredEdge.edge) hword
  simp only [List.map_append] at hm
  obtain ⟨hxy, _, hcd⟩ := connected_prefix_unique hx hy hm
  have hlen : xs.length = ys.length := by
    simpa only [List.length_map] using congrArg List.length hxy
  obtain ⟨hxs, htail⟩ := (List.append_eq_append_iff_of_size_eq_left hlen).mp hword
  exact ⟨hxs, htail, hcd⟩

end KroneckerAlgebraic
