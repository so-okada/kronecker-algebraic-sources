import KroneckerAlgebraic.PartialDecomposition
/-! The final vertical edge of a completed colored word in Lemma 3.37. -/
set_option autoImplicit false
namespace KroneckerAlgebraic
open KroneckerStack

/-- If `tail` executes from the root with debt `j` to a state with no open node, then the last
edge of `w ++ tail` is a vertical edge and the word before it has root debt one. -/
theorem PartialBuild.close {m : ℕ} {tail : List (ColoredEdge m)} :
    ∀ {w : List (ColoredEdge m)} {j d c : ℕ}, PartialBuild m w j d →
      execute (tail.map ColoredEdge.edge) ⟨(d : ℤ) + 1, [⟨j, 1⟩]⟩ =
        some ⟨(c : ℤ) + 1, []⟩ →
      ∃ pre e k, w ++ tail = pre ++ [e] ∧ e.edge = .V k ∧
        Partial m (pre.map ColoredEdge.edge) 1 (c + k) := by
  induction hn : tail.length using Nat.strong_induction_on generalizing tail with
  | ind n ih =>
    intro w j d c hw hr
    have hj := hw.sound.1
    cases tail with
    | nil => simp [execute] at hr
    | cons e tail =>
      cases he : e.edge with
      | H g =>
        by_cases hg : g = 0
        · subst g
          have hr' : execute (tail.map ColoredEdge.edge)
              ⟨((d + 1 : ℕ) : ℤ) + 1, [⟨j, 1⟩]⟩ = some ⟨(c : ℤ) + 1, []⟩ := by
            simpa [List.map_cons, he, execute, step, Nat.cast_add, add_assoc] using hr
          obtain ⟨pre, last, k, hsplit, hl, hp⟩ :=
            ih tail.length (by simp at hn; omega) rfl (hw.horizontal e he) hr'
          exact ⟨pre, last, k, by simpa [List.append_assoc] using hsplit, hl, hp⟩
        · obtain ⟨pre, post, b, hsplit, hc, hp⟩ :=
            extract_colored_child he (by omega) (by simp) hr (by simp)
          have hlt : post.length < n := by
            simp only [List.length_cons] at hn
            have hl := congrArg List.length hsplit
            simp only [List.length_append] at hl
            omega
          have hp' : execute (post.map ColoredEdge.edge)
              ⟨((d + b + 1 : ℕ) : ℤ) + 1, [⟨j, 1⟩]⟩ = some ⟨(c : ℤ) + 1, []⟩ := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hp
          obtain ⟨pre', last, k, hsplit', hl, hpre⟩ :=
            ih post.length hlt rfl (hw.child hc) hp'
          exact ⟨pre', last, k, by simpa [hsplit, List.append_assoc] using hsplit', hl, hpre⟩
      | V k =>
        have hr0 := hr
        simp only [List.map_cons, he, execute, step] at hr0
        have hk : k ≤ d := by
          by_contra hkd
          have hh : ¬ (0 < j ∧ (1 : ℤ) ≤ (d : ℤ) + 1 - k) := by omega
          simp [hh] at hr0
        have hstep : 0 < j ∧ (1 : ℤ) ≤ (d : ℤ) + 1 - k := by omega
        simp only [hstep] at hr0
        by_cases hj1 : j = 1
        · subst j
          simp only [↓reduceIte] at hr0
          obtain ⟨ht, hs⟩ := execute_empty_stack hr0
          have ht' : tail = [] := by simpa using ht
          subst tail
          have hb := congrArg State.balance hs
          dsimp at hb
          have hd : d = c + k := by omega
          exact ⟨w, e, k, rfl, he, by simpa [hd] using hw.sound⟩
        · have hj0 : 0 < j - 1 := by omega
          have hbuild : PartialBuild m (w ++ [e]) (j - 1) (d - k) := by
            apply PartialBuild.vertical (j := j - 1) (k := k) _ hj0 e he
            simpa [Nat.sub_add_cancel hk, Nat.sub_add_cancel hj] using hw
          have hr' : execute (tail.map ColoredEdge.edge)
              ⟨((d - k : ℕ) : ℤ) + 1, [⟨j - 1, 1⟩]⟩ = some ⟨(c : ℤ) + 1, []⟩ := by
            simpa [hj1, Nat.cast_sub hk, sub_add_eq_add_sub] using hr0
          obtain ⟨pre, last, l, hsplit, hl, hp⟩ :=
            ih tail.length (by simp at hn; omega) rfl hbuild hr'
          exact ⟨pre, last, l, by simpa [List.append_assoc] using hsplit, hl, hp⟩

/-- Lemma 3.37. A completed colored word of balance c consists of a prefix of
root debt one and balance c + k followed by a colored vertical edge of grade k. -/
theorem connected_iff_partial_last {m c : ℕ} {w : List (ColoredEdge m)} :
    Connected m (w.map ColoredEdge.edge) c ↔
      ∃ pre e k, w = pre ++ [e] ∧ e.edge = .V k ∧
        Partial m (pre.map ColoredEdge.edge) 1 (c + k) := by
  constructor
  · intro h
    obtain ⟨g, rest, he, hr⟩ := connected_node h
    cases w with
    | nil => simp at he
    | cons e w =>
      simp only [List.map_cons, List.cons.injEq] at he
      have hw := PartialBuild.root e (g + 1) he.1 (by omega)
      exact hw.close (by simpa [he.2] using hr)
  · rintro ⟨pre, e, k, rfl, he, hp⟩
    simpa [he] using partial_complete hp (by simpa [he, Edge.grade] using e.legal)

end KroneckerAlgebraic
