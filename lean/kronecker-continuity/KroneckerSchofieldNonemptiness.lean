import KroneckerCanonicalClosedApproximableFromFundamental
import KroneckerSchofieldStable

/-!
For (1.3), see Schofield [20, Theorem 6.1] and [21, Theorem 4.1].
The existence proof uses finite graph charts and a measure-zero argument.
SCHOFIELD.md records the sign conventions, the real-root case and necessity.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerSchofieldNonemptiness
open KroneckerCanonicalKroneckerModuli KroneckerFiniteQuiverHom
open KroneckerOrdinarySingularEuler KroneckerManuscriptTarget
open KroneckerNegativeTitsSymmetry

/-- A stable representation exists in every positive imaginary-root dimension
for the m-arrow quiver with m ≥ 3, including noncoprime dimensions. -/
theorem schofield_imaginary_stable (m a b : ℕ) :
    3 ≤ m → 0 < a → 0 < b →
    (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 0 →
    ∃ R : Representation (source m) (target m) (dimension a b),
      Stable (character a b) R :=
  KroneckerSchofield.schofield_imaginary_stable m a b

/-- For arrows from the a-dimensional source to the b-dimensional target,
Schofield's antisymmetric Euler form is the negative of m times our weight. -/
theorem schofield_euler_difference (m a b u v : ℤ) :
    (u*a+v*b-m*u*b) - (a*u+b*v-m*a*v) = m*(a*v-b*u) := by ring

/-- The positive inequality in Schofield 1992, Theorem 6.1, is precisely
the negative-weight stability convention of this project. -/
theorem schofield_stability_sign (m a b u v : ℤ) (hm : 0 < m) :
    0 < (u*a+v*b-m*u*b) - (a*u+b*v-m*a*v) ↔ b*u-a*v < 0 := by
  rw [schofield_euler_difference, mul_pos_iff_of_pos_left hm, sub_pos, sub_neg]

/-- Reineke uses dimensions (b,a) for arrows 2 -> 1. Cross-multiplying
his slope inequality gives exactly the sign of our weight b*u-a*v. -/
theorem stability_cross_product (m a b u v : ℤ) :
    m*(u-v)*(a+b) - m*(a-b)*(u+v) = 2*m*(b*u-a*v) := by ring

theorem stability_sign (m a b u v : ℤ) (hm : 0 < m) :
    m*(u-v)*(a+b) - m*(a-b)*(u+v) < 0 ↔ b*u-a*v < 0 := by
  rw [stability_cross_product]
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ (b := b*u-a*v) (c := 0) (by positivity : 0 < 2*m))

theorem imaginary_nonempty (m a b : ℕ) (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b)
    (hq : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 0) :
    Nonempty (space m a b) :=
  (space_nonempty_iff m a b).mpr (schofield_imaginary_stable m a b hm ha hb hq)

/-- Equation (1.3) for all positive dimensions, without the coprimality hypothesis. -/
theorem nonempty_iff (m a b : ℕ) (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    Nonempty (space m a b) ↔ (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 1 := by
  constructor
  · exact KroneckerCanonicalTitsNecessary.tits_le_one m a b ha
  · intro hq
    by_cases hi : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 0
    · exact imaginary_nonempty m a b hm ha hb hi
    · exact KroneckerRealRootRealization.nonempty m hm a b (by omega)

variable (H : ∀ m a b, Admissible (space m a b))

/-- Equation (1.3). The nonemptiness criterion on positive coprime pairs. -/
theorem nonempty_domain : NonemptyDomain (KroneckerCanonicalKroneckerModuli.family H) := by
  intro m hm a b ha hb _
  exact nonempty_iff m a b hm ha hb

/-- Lemma 6.8. Approximation by dimension pairs with nonempty stable moduli spaces. -/
theorem slope_approximable : SlopeApproximable (KroneckerCanonicalKroneckerModuli.family H) := by
  intro m hm r hr
  apply KroneckerCanonicalClosedApproximableFromFundamental.approximable H m hm
    (fun c d hc hcd _ _ hq => ?_) r hr
  exact imaginary_nonempty m c d hm hc (lt_of_lt_of_le hc hcd) (le_of_lt hq)

end KroneckerSchofieldNonemptiness
#print axioms KroneckerSchofieldNonemptiness.schofield_stability_sign
#print axioms KroneckerSchofieldNonemptiness.nonempty_iff
#print axioms KroneckerSchofieldNonemptiness.slope_approximable
