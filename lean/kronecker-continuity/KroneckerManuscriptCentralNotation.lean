import KroneckerManuscriptFiniteStatements

/-!
# Euler characteristics near slope one

The internal expression E M r a is the Euler characteristic of dimension (a,a+r) for three
arrows. The parameter r here is the dimension offset, not the slope b/a.

PDF references:
- Corollary 9.1 (`cor:central`, p. 172)
-/
set_option autoImplicit false
noncomputable section
namespace KroneckerManuscriptCentralNotation
open KroneckerManuscriptTarget

/-- Corollary 9.1. The three-arrow Euler characteristic for dimension pair (a,a+r), where r is the
dimension offset. -/
def E (M : ModuliFamily) (r a : ℕ) : ℤ := euler M 3 a (a+r)

theorem E_eq (M : ModuliFamily) (r a : ℕ) :
    E M r a = euler M 3 a (a+r) := rfl

theorem E_real (G : KroneckerScopedModuli.Geometry) (r a : ℕ) :
    (E (KroneckerScopedCanonicalPublishedEuler.family G) r a : ℝ) =
      KroneckerScopedWeistCentralLowerLimit.E G a r := rfl

end KroneckerManuscriptCentralNotation

