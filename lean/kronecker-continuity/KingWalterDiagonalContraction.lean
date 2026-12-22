import KingWalterSingularDual

/-!
The diagonal contraction, inspired by AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/WeilCohomology/Concrete/DiagonalExpansion.lean
at 0fda22615cc667db43a1f335ab21abba659c976e (sum_trace_mul_smul).
This version works directly with the degreewise duals of rational singular
homology. Only the classes used to expand the diagonal need a product formula.
The cup operations and integration map are explicit parameters.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerApplicationScope KroneckerOrdinarySingularEuler

variable (X : TopCat.{0})

abbrev DualProduct := TotalDual X →ₗ[ℚ] TotalDual X →ₗ[ℚ] TotalDual X

def externalDual (m : DualProduct (squareSpace X)) (a b : TotalDual X) :
    TotalDual (squareSpace X) := m (pullDual (firstMap X) a) (pullDual (secondMap X) b)

/-- Only the first factor is required to be even. -/
def leftEvenSpan (m : DualProduct (squareSpace X)) : Submodule ℚ (TotalDual (squareSpace X)) :=
  Submodule.span ℚ {z | ∃ a ∈ evenDual X, ∃ b, externalDual X m a b = z}

def contractDual (m : DualProduct (squareSpace X))
    (push : TotalDual (squareSpace X) →ₗ[ℚ] TotalDual X) (a : TotalDual X) :
    TotalDual (squareSpace X) →ₗ[ℚ] TotalDual X :=
  push.comp (m.flip (pullDual (secondMap X) a))

variable (u : DualProduct X) (m : DualProduct (squareSpace X))
    (push : TotalDual (squareSpace X) →ₗ[ℚ] TotalDual X) (tr : TotalDual X →ₗ[ℚ] ℚ)

theorem contract_external
    (hassoc : ∀ z v w, m (m z v) w = m z (m v w))
    (hp : ∀ b a, m (pullDual (secondMap X) b) (pullDual (secondMap X) a) =
      pullDual (secondMap X) (u b a))
    (ht : ∀ b c, push (externalDual X m b c) = tr c • b)
    (a b c : TotalDual X) :
    contractDual X m push a (externalDual X m b c) = tr (u c a) • b := by
  change push (m (m (pullDual (firstMap X) b) (pullDual (secondMap X) c))
    (pullDual (secondMap X) a)) = _
  rw [hassoc, hp]
  exact ht b (u c a)

theorem contract_left_even
    (hassoc : ∀ z v w, m (m z v) w = m z (m v w))
    (hp : ∀ b a, m (pullDual (secondMap X) b) (pullDual (secondMap X) a) =
      pullDual (secondMap X) (u b a))
    (ht : ∀ b c, push (externalDual X m b c) = tr c • b)
    (a : TotalDual X) :
    leftEvenSpan X m ≤ (evenDual X).comap (contractDual X m push a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,c,rfl⟩
  change contractDual X m push a (externalDual X m b c) ∈ evenDual X
  rw [contract_external X u m push tr hassoc hp ht]
  exact (evenDual X).smul_mem _ hb

theorem contract_diagonal (δ : TotalDual (squareSpace X))
    (hdiag : ∀ a, m δ (pullDual (firstMap X) a) = m δ (pullDual (secondMap X) a))
    (hproj : ∀ z a, push (m z (pullDual (firstMap X) a)) = u (push z) a)
    (hnorm : ∀ a, u (push δ) a = a) (a : TotalDual X) :
    contractDual X m push a δ = a := by
  change push (m δ (pullDual (secondMap X) a)) = _
  rw [← hdiag, hproj, hnorm]

/-- The parity argument requires neither a chosen basis nor a global tensor
product isomorphism. The input on the diagonal is membership in a span. -/
theorem odd_vanishing_of_diagonal (hX : Admissible X)
    (hassoc : ∀ z v w, m (m z v) w = m z (m v w))
    (hp : ∀ b a, m (pullDual (secondMap X) b) (pullDual (secondMap X) a) =
      pullDual (secondMap X) (u b a))
    (ht : ∀ b c, push (externalDual X m b c) = tr c • b)
    (δ : TotalDual (squareSpace X))
    (hdiag : ∀ a, m δ (pullDual (firstMap X) a) = m δ (pullDual (secondMap X) a))
    (hproj : ∀ z a, push (m z (pullDual (firstMap X) a)) = u (push z) a)
    (hnorm : ∀ a, u (push δ) a = a)
    (he : δ ∈ leftEvenSpan X m) :
    ∀ n, Odd n → betti X n = 0 := by
  apply (evenDual_iff X hX).mp
  apply top_unique
  intro a _
  have h : contractDual X m push a δ ∈ evenDual X :=
    contract_left_even X u m push tr hassoc hp ht a he
  rw [contract_diagonal X u m push δ hdiag hproj hnorm] at h
  exact h

end KingWalterExperiment
