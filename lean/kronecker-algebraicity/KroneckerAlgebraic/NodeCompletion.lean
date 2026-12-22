import KroneckerAlgebraic.NodeGrammar
import Mathlib.Tactic
/-! Completion of a word of root debt one by a vertical edge in Lemma 3.37. -/
set_option autoImplicit false

namespace KroneckerAlgebraic
open KroneckerStack

/-- Lemma 3.37 in the stack model. A vertical edge of grade k completes the word with
balance c exactly when j = 1, k ≤ m, k ≤ d and c = d − k. -/
theorem partial_complete_iff {m j d k c : ℕ} {word : List Edge}
    (h : Partial m word j d) :
    Connected m (word ++ [Edge.V k]) c ↔
      j = 1 ∧ k ≤ m ∧ k ≤ d ∧ c = d - k := by
  obtain ⟨hj, hlegal, g, rest, hg, rfl, hr⟩ := h
  have hall : (Edge.H g :: rest).all (fun e => decide (e.grade ≤ m)) = true := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hlegal
  have hall' : ((Edge.H g :: rest) ++ [Edge.V k]).all
      (fun e => decide (e.grade ≤ m)) = decide (k ≤ m) := by
    rw [List.all_append, hall]
    simp only [List.all_cons, List.all_nil, Bool.true_and, Bool.and_true, Edge.grade]
    rfl
  change accept m ((Edge.H g :: rest) ++ [Edge.V k]) = some c ↔ _
  unfold accept
  rw [hall']
  simp only [List.cons_append]
  by_cases hkm : k ≤ m
  · simp only [hkm, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show g ≠ 0 by omega, execute_append, hr, Option.bind_some, execute, step]
    by_cases hj1 : j = 1
    · subst j
      simp only [show 0 < 1 by omega, true_and, ↓reduceIte]
      split_ifs <;> simp_all <;> omega
    · split_ifs <;> simp_all
  · simp [hkm]

end KroneckerAlgebraic
