import KroneckerAlgebraic.NotarantonioYurkevich
import KroneckerAlgebraic.NotarantonioYurkevich.Cycle
import KroneckerAlgebraic.CountingSystem

/-!
# Algebraicity of the counting entries

Lemma 4.9, Claim 2, follows by applying `countingSystem_algebraic` to the
proved specialization of Notarantonio–Yurkevich, Theorem 1.3. The weighted
system of Definition 4.8 also admits an explicit lift of the counting series.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY

/-- Existence, uniqueness and algebraicity for the specialization in
`CatalyticSystem`. Uniqueness holds among all solutions. -/
theorem unique_algebraic_solution {ι : Type} [Fintype ι] {k : ℕ}
    (Q : ι → CatalyticExpr ι k) :
    ∃ F : ι → BalanceSeries, SatisfiesSystem Q F ∧
      (∀ G, SatisfiesSystem Q G → G = F) ∧
      ∀ i, IsAlgebraic (Polynomial (Polynomial ℚ)) (F i) := by
  obtain ⟨F, hF, hu⟩ := system_existsUnique Q
  exact ⟨F, hF, hu, notarantonio_yurkevich ι k Q F hF⟩

/-- Lemma 4.9, Claim 2. Every entry is algebraic for any labelled cycle and
any positive number of arrows. -/
theorem counting_algebraic {m L : ℕ} (W : Fin L → Bool) (hm : 0 < m)
    (i : RDebtCountIdx m L) :
    IsAlgebraic (Polynomial (Polynomial ℚ)) (countingSystem W i) :=
  countingSystem_algebraic notarantonio_yurkevich W hm i

/-- The counting series themselves satisfy the first-order system after
weighting and substituting `t = x^(m + 1)`. -/
theorem lifted_counts {m L : ℕ} (W : Fin L → Bool) (hm : 0 < m) :
    SatisfiesSystem (auxSystem m (CycleSystem.rhs W hm))
      (liftFamily m (countingSystem W)) :=
  cycle_lift W hm (countingSystem_satisfies W hm)

end KroneckerAlgebraic.NY
