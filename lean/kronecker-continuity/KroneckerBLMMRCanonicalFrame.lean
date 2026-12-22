import KroneckerPublishedEnumerationApplication

/-! A concrete admissible frame in every positive bidegree. Translating a
Bézout solution by a positive multiple of (a,b) preserves the determinant.
This also handles the cases a = 1, b = 1 and a = b. -/
noncomputable section
set_option autoImplicit false
namespace BLMMR410.Canonical
open KroneckerDyck KroneckerSourceMaximalPath KroneckerSourcePartitionSums

def shift (a b : ℕ) : ℤ := max 0 (max (Nat.gcdA a b) (-Nat.gcdB a b))
def width (a b : ℕ) := ((a : ℤ) * (shift a b + 1) + Nat.gcdB a b).toNat
def height (a b : ℕ) := ((b : ℤ) * (shift a b + 1) - Nat.gcdA a b).toNat

theorem admissible {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a ≤ width a b ∧ b ≤ height a b ∧
    Maximal (width a b) (height a b) (pathShape (width a b) (height a b)) ∧
    (a : ℤ) * height a b - (b : ℤ) * width a b = -(Nat.gcd a b : ℕ) := by
  have hn : 0 ≤ shift a b := le_max_left _ _
  have hu : Nat.gcdA a b ≤ shift a b :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hv : -Nat.gcdB a b ≤ shift a b :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hx : (a : ℤ) ≤ (a : ℤ) * (shift a b + 1) + Nat.gcdB a b := by
    linarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) hn]
  have hy : (b : ℤ) ≤ (b : ℤ) * (shift a b + 1) - Nat.gcdA a b := by
    linarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ b by omega) hn]
  have wx : (width a b : ℤ) = (a : ℤ) * (shift a b + 1) + Nat.gcdB a b :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hx)
  have wy : (height a b : ℤ) = (b : ℤ) * (shift a b + 1) - Nat.gcdA a b :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hy)
  have h₁ : a ≤ width a b := by omega
  have h₂ : b ≤ height a b := by omega
  refine ⟨h₁, h₂, dyck_maximal (ha.trans_le h₁) (hb.trans_le h₂), ?_⟩
  rw [wx, wy, Nat.gcd_eq_gcd_ab]
  ring

/-- A fixed coefficient with no choice of witnesses. -/
def count (a b : ℕ) (P : Nat.Partition a × Nat.Partition b) : ℕ :=
  coefficient (width a b + height a b) a b (pathShape (width a b) (height a b)) P

end BLMMR410.Canonical
