import KroneckerStack

set_option autoImplicit false

/-! Lemmas 3.25–3.27. Soundness of the root-debt extensions for `KroneckerStack.execute`, the Lean construction
of h-precursors and debts. `Partial m word j d` states that `word` has positive root debt `j`
and final relative balance `d`, and that the root is the only open node. -/
namespace KroneckerAlgebraic
open KroneckerStack

/-- Definition 2.36 in the stack model for positive root debt j and relative balance d. -/
def Partial (m : ℕ) (word : List Edge) (j d : ℕ) : Prop :=
  0 < j ∧ (∀ e ∈ word, e.grade ≤ m) ∧
    ∃ g rest, 0 < g ∧ word = .H g :: rest ∧
      execute rest ⟨1, [⟨g, 1⟩]⟩ = some ⟨(d : ℤ) + 1, [⟨j, 1⟩]⟩

/-- Lemma 3.25. A positively graded root by itself has relative balance zero. -/
theorem partial_root {m j : ℕ} (hj : 0 < j) (hm : j ≤ m) :
    Partial m [.H j] j 0 := by
  exact ⟨hj, by simpa [Edge.grade] using hm, j, [], hj, rfl, rfl⟩

/-- Lemma 3.25. Appending a horizontal edge of grade zero raises the balance by one. -/
theorem partial_horizontal {m j d : ℕ} {word : List Edge}
    (h : Partial m word j d) : Partial m (word ++ [.H 0]) j (d + 1) := by
  obtain ⟨hj, hlegal, g, rest, hg, rfl, hr⟩ := h
  refine ⟨hj, ?_, g, rest ++ [.H 0], hg, rfl, ?_⟩
  · exact List.forall_mem_append.mpr ⟨hlegal, by simp [Edge.grade]⟩
  · rw [execute_append, hr]
    simp [execute, step, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Lemma 3.26. Appending a connected word of surplus `c` (a child) raises the final relative balance by
`c + 1` and leaves the root debt unchanged. -/
theorem partial_child {m j d c : ℕ} {word child : List Edge}
    (h : Partial m word j d) (hc : Connected m child c) :
    Partial m (word ++ child) j (d + c + 1) := by
  obtain ⟨hj, hlegal, g, rest, hg, rfl, hr⟩ := h
  obtain ⟨hnode, hchild⟩ := connected_iff.mp hc
  refine ⟨hj, ?_, g, rest ++ child, hg, rfl, ?_⟩
  · exact List.forall_mem_append.mpr ⟨hlegal, hchild⟩
  · rw [execute_append, hr]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      execute_node hnode ⟨(d : ℤ) + 1, [⟨j, 1⟩]⟩ (by simp)

/-- Lemma 3.27. A vertical extension uses one unit of root debt and k units of balance. -/
theorem partial_vertical {m j d k : ℕ} {word : List Edge}
    (h : Partial m word (j + 1) (d + k)) (hj : 0 < j) (hk : k ≤ m) :
    Partial m (word ++ [.V k]) j d := by
  obtain ⟨_, hlegal, g, rest, hg, rfl, hr⟩ := h
  refine ⟨hj, ?_, g, rest ++ [.V k], hg, rfl, ?_⟩
  · exact List.forall_mem_append.mpr ⟨hlegal, by simpa [Edge.grade] using hk⟩
  · rw [execute_append, hr]
    simp [execute, step, show j ≠ 0 by omega]
    omega

theorem partial_complete {m d k : ℕ} {word : List Edge}
    (h : Partial m word 1 (d + k)) (hk : k ≤ m) :
    Connected m (word ++ [.V k]) d := by
  obtain ⟨_, hlegal, g, rest, hg, rfl, hr⟩ := h
  apply connected_iff.mpr
  refine ⟨?_, ?_⟩
  · refine ⟨g - 1, rest ++ [.V k], ?_, ?_⟩
    · simp [show g - 1 + 1 = g by omega]
    · rw [show g - 1 + 1 = g by omega, execute_append, hr]
      simp [execute, step]
      omega
  · exact List.forall_mem_append.mpr ⟨hlegal, by simpa [Edge.grade] using hk⟩

end KroneckerAlgebraic
