import KroneckerBLMMR410
import KroneckerScopedModuli

/-! Statement of finite enumeration for Proposition 2.35.
The primitive proof and the application to colored gradings share this type. -/
noncomputable section
set_option autoImplicit false
namespace KroneckerFiniteCoefficientIntegration
open KroneckerScopedModuli KroneckerSourceMaximalPath
open KroneckerSourcePartitionSums KroneckerPublishedEnumerationApplication
open scoped BigOperators

/-- Proposition 2.35. Counts by partition pair on the maximal path and their
weighted sum m E_m(a,b) for positive coprime dimensions. -/
structure FiniteEnumeration (G : Geometry) where
  lambda : ∀ a b, Nat.Partition a × Nat.Partition b → ℕ
  count : ∀ a b d₁ d₂ (shape : ℕ → Bool), 0<a → 0<b → a≤d₁ → b≤d₂ →
    Maximal d₁ d₂ shape → (a:ℤ)*d₂-(b:ℤ)*d₁=-(Nat.gcd a b:ℕ) →
    ∀ P : Nat.Partition a × Nat.Partition b,
      lambda a b P=coefficient (d₁+d₂) a b shape P
  primitive_euler : ∀ m a b, 3≤m → 0<a → 0<b → a.Coprime b →
    (∑ P : Nat.Partition a × Nat.Partition b, (lambda a b P:ℚ) *
      sigWeight (incoming m).coeff (incoming m).coeff P) =
      (m:ℚ)*(G.euler (KroneckerAllMPublishedDatum.datum m a b):ℚ)

end KroneckerFiniteCoefficientIntegration
end
