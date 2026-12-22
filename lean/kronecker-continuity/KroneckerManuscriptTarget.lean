import KroneckerLogic
import KroneckerEndpointRoots
import KroneckerOrdinarySingularEuler

/-! Theorem 1.1 (`thm:main`) for the stable orbit quotient.
`theorem_1_1_of_presentation` transfers the result to families with stable quotient
presentations. `theorem_1_1_analytic` applies it to the stable Proj image on positive
coprime pairs. See ../REINEKE.md. Corollary 10.12 gives the separate upper bound. -/
noncomputable section
set_option autoImplicit false
namespace KroneckerManuscriptTarget
open KroneckerOrdinarySingularEuler KroneckerEndpointRoots KroneckerLogic

/-- Theorem 1.1. Spaces indexed by m, a and b, with finite rational homology
for Eₘ(a,b). The transfer theorem specifies the required projections. -/
structure ModuliFamily where
  space : ℕ → ℕ → ℕ → TopCat.{0}
  finiteHomology : ∀ m a b, Admissible (space m a b)

/-- Theorem 1.1. The ordinary topological Euler characteristic Eₘ(a,b) for the chosen family. -/
def euler (M : ModuliFamily) (m a b : ℕ) : ℤ :=
  ordinaryEuler (M.space m a b) (M.finiteHomology m a b)

/-- Theorem 1.1. Membership in 𝒜ₘ requires positive coprime dimensions and a nonempty space. The
arithmetic criterion for the canonical family is `KroneckerSchofieldNonemptiness.nonempty_domain`. -/
def Allowed (M : ModuliFamily) (m a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ Nonempty (M.space m a b)

/-- Theorem 1.1. The type of pairs in 𝒜ₘ for the chosen family. -/
abbrev Dimension (M : ModuliFamily) (m : ℕ) :=
  {p : ℕ × ℕ // Allowed M m p.1 p.2}

/-- Theorem 1.1. The source dimension a tending to infinity in (1.2). -/
def height {M : ModuliFamily} {m : ℕ} (p : Dimension M m) : ℕ := p.val.1
/-- Theorem 1.1. The ratio b/a in the joint limit (1.2). -/
def slope {M : ModuliFamily} {m : ℕ} (p : Dimension M m) : ℝ :=
  (p.val.2 : ℝ) / p.val.1
/-- Theorem 1.1. The normalized logarithm log(Eₘ(a,b))/a in (1.2). -/
def value {M : ModuliFamily} {m : ℕ} (p : Dimension M m) : ℝ :=
  Real.log (euler M m p.val.1 p.val.2 : ℝ) / p.val.1

/-- Theorem 1.1. The closed interval 𝓘ₘ of limiting slopes. -/
def interval (m : ℕ) : Set ℝ := Set.Icc (lowerRoot m) (upperRoot m)
/-- Theorem 1.1. The open interval on which the limit function is strictly positive. -/
def interior (m : ℕ) : Set ℝ := Set.Ioo (lowerRoot m) (upperRoot m)
def bound (m : ℕ) (r : ℝ) : ℝ :=
  (m : ℝ) * Real.log (2) * Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) - 2)) *
    Real.sqrt ((upperRoot m - r) * (r - lowerRoot m))

/-- Theorem 1.1. Only the restriction of F to 𝓘ₘ is constrained. The real-valued profile is
nonnegative there. The joint limit includes admissible real-root dimensions approaching either
endpoint from outside the interval. -/
def MainConclusion (M : ModuliFamily) (m : ℕ) : Prop :=
  ∃ F : ℝ → ℝ,
    ContinuousOn F (interval m) ∧
    F (lowerRoot m) = 0 ∧ F (upperRoot m) = 0 ∧
    (∀ r ∈ interior m, 0 < F r) ∧
    (∀ r ∈ interval m,
      0 ≤ F r ∧
      JointLimit (height (M := M) (m := m)) slope value r (F r))

/-- Theorem 1.1. The continuity and joint-limit conclusion for every integer m ≥ 3. -/
def AllMConclusion (M : ModuliFamily) : Prop :=
  ∀ m : ℕ, 3 ≤ m → MainConclusion M m

/-- Theorem 1.1. Positivity of Eₘ(a,b) on 𝒜ₘ justifies the logarithm in (1.2). Lean defines
`Real.log` on all real numbers. -/
def PositiveEuler (M : ModuliFamily) : Prop :=
  ∀ m, 3 ≤ m → ∀ a b, Allowed M m a b → 0 < euler M m a b

/-- Theorem 1.1. The nonvacuity condition for the limit (1.2), established in Lemma 6.8. -/
def SlopeApproximable (M : ModuliFamily) : Prop :=
  ∀ m, 3 ≤ m → ∀ r ∈ interval m,
    Approximable (height (M := M) (m := m)) slope r

/-- Equation (1.3) (`eq:nonempty-domain`). The arithmetic characterization of 𝒜ₘ. -/
def NonemptyDomain (M : ModuliFamily) : Prop :=
  ∀ m, 3 ≤ m → ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    (Nonempty (M.space m a b) ↔
      (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ) * a * b ≤ 1)

end KroneckerManuscriptTarget
