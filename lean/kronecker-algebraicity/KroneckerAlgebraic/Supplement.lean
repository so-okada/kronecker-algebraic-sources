import KroneckerAlgebraic.Supplement.Restriction
import KroneckerAlgebraic.Supplement.Concatenation
import KroneckerAlgebraic.Supplement.Matrices
import KroneckerAlgebraic.Supplement.DoubleBlock
import KroneckerAlgebraic.Supplement.Radius
import KroneckerAlgebraic.Supplement.Nonsquare
import KroneckerAlgebraic.Manuscript

/-! Supplementary proofs for Sections 3–5 and 7 of `kronecker-algebraic.tex`.
The main algebraicity and nonconstancy results are independent of these modules.
This file expresses the witness of Lemma 7.3 in the notation of Proposition 7.1. -/
set_option autoImplicit false
namespace KroneckerAlgebraic.Supplement
open Manuscript KroneckerManuscriptTarget

/-- Lemma 7.3, Claims 1 and 2. The ratio at the selected integer slope
is unequal to the square of every rational number. -/
theorem lemma_7_3 (m : ℕ) (hm : 4 ≤ m) :
    (∀ s ∈ ({1, 2, 3} : Set ℝ), s ∈ interior m) ∧
    ∃ s ∈ ({2, 3} : Set ℚ), ∀ x : ℚ, x ^ 2 ≠ DmRat m s / DmRat m 1 := by
  obtain ⟨s, hs, hn⟩ := nonsquare_large m hm
  refine ⟨interior_one_two_three m hm, s, hs, ?_⟩
  intro x hx
  rw [pow_two] at hx
  exact hn ⟨x, hx.symm⟩

end KroneckerAlgebraic.Supplement
