import KroneckerManuscriptFiniteStatements

/-! Lemma 2.1(2) on integer pairs: reflection uses signed subtraction.
No positivity assumption on the reflected second coordinate is required. -/
set_option autoImplicit false
namespace KroneckerIntegerSymmetries

theorem exchange_gcd (a b : ℤ) : Int.gcd b a = Int.gcd a b := Int.gcd_comm _ _

theorem reflection_gcd (m a b : ℤ) : Int.gcd a (m*a-b) = Int.gcd a b := by
  rw [sub_eq_add_neg, Int.gcd_mul_right_add_right, Int.gcd_neg]

/-- Lemma 2.1. The coprimality equivalences in Claim 2(a) for integer dimensions. -/
theorem coprime_symmetries (m a b : ℤ) :
    (Int.gcd a b = 1 ↔ Int.gcd b a = 1) ∧
    (Int.gcd a b = 1 ↔ Int.gcd a (m*a-b) = 1) := by
  constructor
  · rw [Int.gcd_comm a b]
  · rw [reflection_gcd]

theorem exchange_quadratic (m a b : ℤ) :
    m*b*a-b^2-a^2 = m*a*b-a^2-b^2 := by ring

theorem reflection_quadratic (m a b : ℤ) :
    m*a*(m*a-b)-a^2-(m*a-b)^2 = m*a*b-a^2-b^2 := by ring

end KroneckerIntegerSymmetries
