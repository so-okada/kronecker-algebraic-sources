import KroneckerReinekeStableImage
import KroneckerManuscriptTarget

/-! Supplementary form of Theorem 1.1. The family in `theorem_1_1_analytic`
uses the analytic stable image at positive coprime dimensions and the canonical
orbit quotient at all other pairs. The orbit-space theorem `theorem_1_1` is
independent of this construction. See ../REINEKE.md for the Lean source. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.King
open KroneckerAllMPublishedDatum KroneckerManuscriptTarget KroneckerPublishedModuli
open Reineke.Coordinates KroneckerOrdinarySingularEuler

def space (m a b : ℕ) : TopCat.{0} :=
  if 0 < a ∧ 0 < b ∧ Nat.Coprime a b then moduli (datum m a b) else canonical (datum m a b)

theorem finite (m a b : ℕ) : Admissible (space m a b) := by
  unfold space
  split
  · rename_i h
    exact KroneckerCitedGeometry.admissible_of_presentation (moduliPresentation m h.1 h.2.1 h.2.2)
  · exact KroneckerCitedGeometry.canonicalFinite (datum m a b)

/-- The family in `theorem_1_1_analytic`, the supplementary form of Theorem 1.1. -/
def family : ModuliFamily := ⟨space,finite⟩

theorem family_space (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    family.space m a b = moduli (datum m a b) := by
  change space m a b = _
  unfold space
  rw [ite_eq_left ⟨ha,hb,hc⟩]

/-- The extension outside positive coprime dimensions uses the canonical quotient. -/
theorem family_space_of_not (m a b : ℕ) (h : ¬ (0 < a ∧ 0 < b ∧ Nat.Coprime a b)) :
    family.space m a b = canonical (datum m a b) := by
  change space m a b = _
  exact ite_eq_right h

/-- The analytic presentation holds for every number of arrows. -/
def familyPresentation (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    Presentation (datum m a b) (family.space m a b) :=
  (family_space m ha hb hc).symm ▸ moduliPresentation m ha hb hc

/-- The ordinary Euler characteristic agrees with that of the canonical orbit space. -/
theorem family_euler (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    KroneckerManuscriptTarget.euler family m a b =
      ordinaryEuler (canonical (datum m a b)) (KroneckerCitedGeometry.canonicalFinite _) :=
  (KroneckerHomologyHomeomorphism.euler_eq (familyPresentation m ha hb hc).comparison _ _).symm

/-- Supplement to Theorem 1.1. The presentations required by `theorem_1_1_of_presentation`. -/
theorem family_presentations :
    ∀ m, 3 ≤ m → ∀ a b, 0 < a → 0 < b → Nat.Coprime a b →
      Nonempty (Presentation (datum m a b) (family.space m a b)) := by
  exact fun m _ _ _ ha hb hc => ⟨familyPresentation m ha hb hc⟩

end Reineke.King
