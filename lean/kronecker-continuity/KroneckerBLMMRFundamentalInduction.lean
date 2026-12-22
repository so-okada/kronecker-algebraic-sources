import KroneckerBLMMRPrimitive
import KroneckerBLMMRReflectionFrame

/-!
# Reduction of primitive pairs to the fundamental region

At fixed total dimension, exchange puts the smaller entry first.
Outside the fundamental region the reflection step strictly lowers the
total whenever both entries of the reflected pair are positive.
-/

set_option autoImplicit false
namespace BLMMRPrimitive

theorem fundamental_induction {m : ℕ} (P : ℕ → ℕ → Prop)
    (axis : ∀ n : ℕ, 0 < n → P 1 n)
    (exterior : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → m * a ≤ b → P a b)
    (exchange : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → P b a → P a b)
    (reflection : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → b < m * a →
      P (m * a - b) a → P a b)
    (core : ∀ a b : ℕ, 2 ≤ a → a ≤ b → a.Coprime b → 2 * b ≤ m * a → P a b) :
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → P a b := by
  have descend : ∀ n a b : ℕ, a + b = n → 0 < a → 0 < b → a.Coprime b → P a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have sorted : ∀ a b : ℕ, a + b = n → 0 < a → 0 < b → a.Coprime b → a ≤ b → P a b := by
        intro a b hsum ha hb hc hab
        by_cases haxis : a = 1
        · subst a
          exact axis b hb
        by_cases hout : m * a ≤ b
        · exact exterior a b ha hb hc hout
        by_cases hcore : 2 * b ≤ m * a
        · exact core a b (by omega) hab hc hcore
        have hlt : b < m * a := lt_of_not_ge hout
        have hdrop : m * a - b + a < n := by omega
        apply reflection a b ha hb hc hlt
        exact ih (m * a - b + a) hdrop (m * a - b) a rfl (Nat.sub_pos_of_lt hlt) ha
          (Mutation.coprime_reflect hc hlt.le)
      intro a b hsum ha hb hc
      rcases le_total a b with hab | hba
      · exact sorted a b hsum ha hb hc hab
      · exact exchange a b ha hb hc
          (sorted b a ((Nat.add_comm b a).trans hsum) hb ha hc.symm hba)
  intro a b
  exact descend (a + b) a b rfl

end BLMMRPrimitive
