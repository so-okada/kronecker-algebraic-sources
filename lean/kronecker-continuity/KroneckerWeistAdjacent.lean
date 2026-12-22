import KroneckerWeistAdjacentParametrization

/-! Weist, Theorem 6.6, first identity. The theorem `formula`
takes finite enumeration as a hypothesis. The primitive coefficient proof supplies
it in `weist_adjacent`. See ../WEIST-ADJACENT.md. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open KroneckerScopedModuli KroneckerFiniteCoefficientIntegration

theorem formula (G : Geometry) (S : FiniteEnumeration G) :
    KroneckerScopedPublishedAdjacent.Formula G :=
  formula_of_pointed G S (fun m n hm _ => pointed m n hm)

/-- Weist, Theorem 6.6, first identity. The Euler characteristic of the
m-Kronecker moduli space of dimension (a, a + 1) for m ≥ 3 and a ≥ 1. Here a is Weist’s d. -/
theorem weist_adjacent (G : Geometry) (m a : ℕ) :
  3 ≤ m → 0 < a →
    (G.euler (KroneckerAllMPublishedDatum.datum m a (a+1)) : ℝ) =
      (m : ℝ) / (((a : ℝ)+1)*(((m-1 : ℕ) : ℝ)*a+m)) *
        ((((m-1)^2*a+(m-1)*m).choose a : ℕ) : ℝ) := by
  obtain ⟨S⟩ := finite_enumeration G
  exact (formula G S).finite m a

end WeistAdjacent
