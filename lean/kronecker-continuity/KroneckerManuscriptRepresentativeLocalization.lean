import KroneckerManuscriptCountedRepresentatives
import KroneckerManuscriptFixedLocalization
import KroneckerManuscriptCoverClasses

/-!
Lemma 7.81 (`lem:cover-localization`, p. 165) for every universal cover, color
bijection, and family of representatives. The numerical conclusion is
independent of the cover and color bijection: prove it using the word cover,
then identify the support classes for every representative family. This is
an alternative proof of the printed inequality, not a reconstruction of its
chosen embedding into each specified cover.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerManuscriptRepresentativeLocalization
open KroneckerManuscriptCountedRepresentatives KroneckerManuscriptFixedCoverCount
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerScopedWeistApplication KroneckerOrdinarySingularEuler
attribute [local instance] Classical.decEq Classical.propDecidable

theorem representative_localization {n a : ℕ} {x : ℝ}
    (hx : 100000 ≤ x) (ha : ((n : ℝ) + 2) * x = a)
    (ρ : Representatives hx ha) (hρ : Represents hx ha ρ)
    (hc : a.Coprime (n + 2)) :
    ((supportClasses hx ha ρ).card : ℤ) ≤
      ordinaryEuler (KroneckerCanonicalKroneckerModuli.space 3 a (a + n + 2))
        (baseAdmissible KroneckerReadableMain.geometry a (a + n + 2)) := by
  rw [supportClasses_eq hx ha ρ hρ, ← cover_card hx ha]
  exact fixed_cover_localization_manuscript hx ha hc

/-- Lemma 7.81. The localization lower bound for an arbitrary family of representatives. The cover
and color bijection enter the hypotheses only. -/
theorem cover_localization_manuscript {Q : Quiver} (p : Q.Covering K3)
    (_hp : p.IsUniversal) (_c₃ : Equiv.Perm (Fin 3))
    (a k : ℕ) (hk : 2 ≤ k) (ha : 100000 * k ≤ a) (hc : a.Coprime k)
    (ρ : Representatives (ratio_ge a k hk ha) (ratio_eq a k hk))
    (hρ : Represents (ratio_ge a k hk ha) (ratio_eq a k hk) ρ) :
    ((supportClasses (ratio_ge a k hk ha) (ratio_eq a k hk) ρ).card : ℤ) ≤
      ordinaryEuler (KroneckerCanonicalKroneckerModuli.space 3 a (a + k))
        (baseAdmissible KroneckerReadableMain.geometry a (a + k)) := by
  have hnk : k - 2 + 2 = k := Nat.sub_add_cancel hk
  have hc' : a.Coprime (k - 2 + 2) := hnk.symm ▸ hc
  simpa only [Nat.add_assoc, hnk] using
    representative_localization (ratio_ge a k hk ha) (ratio_eq a k hk) ρ hρ hc'

end KroneckerManuscriptRepresentativeLocalization
