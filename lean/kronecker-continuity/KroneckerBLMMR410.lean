import KroneckerBLMMRFrameIndependence
import Mathlib.RingTheory.PowerSeries.Basic

/-! BLMMR Theorem 4.10(2). We construct the counting series from frame independence (Burcroff, Lee and Mou, Theorem 5.17 and (5.35), arXiv:2503.03719). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerFiniteEnumerationSourceSplit
open KroneckerSourceMaximalPath KroneckerSourcePartitions KroneckerSourcePartitionSums
open KroneckerPublishedEnumerationApplication
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- BLMMR Theorem 4.10(2): the negative-determinant counting statement,
with its coefficient series specialized to incoming polynomials (1+x)^m.
The first partition records vertical weights, the second horizontal weights.
The fields `wall`, `constant`, and `expansion` package that series algebraically.
KroneckerBLMMRCanonicalPrimitive proves the Euler identity in degree one. -/
structure BLMMRTheorem410 where
  lambda : ∀ a b, Nat.Partition a × Nat.Partition b → ℕ
  count : ∀ a b d₁ d₂ (shape : ℕ → Bool), 0 < a → 0 < b → a ≤ d₁ → b ≤ d₂ →
    Maximal d₁ d₂ shape → (a : ℤ) * d₂ - (b : ℤ) * d₁ = -(Nat.gcd a b : ℕ) →
    ∀ P : Nat.Partition a × Nat.Partition b,
      lambda a b P = coefficient (d₁ + d₂) a b shape P
  wall : ℕ → ℕ → ℕ → PowerSeries ℚ
  constant : ∀ m a b, PowerSeries.constantCoeff (wall m a b) = 1
  expansion : ∀ m a b k, 3 ≤ m → 0 < a → 0 < b → a.Coprime b → 0 < k →
    PowerSeries.coeff k (wall m a b) =
      ∑ P : Nat.Partition (k * a) × Nat.Partition (k * b),
      (lambda (k * a) (k * b) P : ℚ) *
        sigWeight (incoming m).coeff (incoming m).coeff P

end KroneckerFiniteEnumerationSourceSplit

namespace BLMMR410
open KroneckerSourcePartitionSums KroneckerPublishedEnumerationApplication
open KroneckerFiniteEnumerationSourceSplit

def wall (m a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 1 else
    ∑ P : Nat.Partition (k*a) × Nat.Partition (k*b),
      (lambda (k*a) (k*b) P : ℚ) *
        sigWeight (incoming m).coeff (incoming m).coeff P

def witness : BLMMRTheorem410 where
  lambda := BLMMR410.lambda
  count := BLMMR410.count
  wall := BLMMR410.wall
  constant := by
    intro m a b
    simp [wall]
  expansion := by
    intro m a b k _ _ _ _ hk
    rw [wall,PowerSeries.coeff_mk,ite_eq_right hk.ne']

theorem blmmr_theorem_4_10 : Nonempty BLMMRTheorem410 := ⟨witness⟩

end BLMMR410
