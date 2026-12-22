import KroneckerReinekeAcyclicBundle
import KroneckerCitedGeometry

/-! Apply the general comparison to finite supports of word covers.
These results identify the terms of the localization formula without
assuming the formula or positivity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Acyclic
open KroneckerPublishedModuli KroneckerOrdinarySingularEuler Reineke.Coordinates
open KroneckerApplicationScope KroneckerCitedGeometry KroneckerWeistApplicationGates
open KroneckerPublishedCoverGates
attribute [local instance] Classical.propDecidable Classical.decEq
variable {D : Datum}

theorem admissible (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    Admissible (King.moduli D) := (euler_comparison hz ha hb).choose

def euler (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) : ℤ :=
  ordinaryEuler (King.moduli D) (admissible hz ha hb)

variable (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    {d : (wordCover D).V →₀ ℕ} (hd : Compatible D d)

include hz hd in
theorem support_nonzero : Nonzero (coverDatum D d) :=
  KroneckerPublishedCoverGates.cover_nonzero D d
    (KroneckerPublishedCoverGates.compatible_nonzero D d hz hd)

def supportPresentation (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (hd : Compatible D d) :
    Presentation (coverDatum D d) (King.moduli (coverDatum D d)) :=
  presentation (support_nonzero hz hd) (KroneckerPublishedCoverGates.cover_acyclic D d ha)
    (KroneckerPublishedCoverGates.cover_balanced D d hb hd)

theorem support_principal (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (hd : Compatible D d) :
    Bundle.Principal (coverDatum D d) (supportPresentation hz ha hb hd).project :=
  Bundle.principal _ (support_nonzero hz hd)

def supportComparison (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (hd : Compatible D d) :
    canonical (coverDatum D d) ≃ₜ King.moduli (coverDatum D d) :=
  KroneckerPublishedModuli.Presentation.comparison (supportPresentation hz ha hb hd)

variable (G : KroneckerScopedModuli.Geometry)

def scopedComparison (D : Datum) [Covered D] (hz : Nonzero D) :
    G.space D ≃ₜ King.moduli D :=
  (G.comparison D).symm.trans (comparison hz (covered_acyclic D) (covered_balanced D))

theorem scoped_euler (D : Datum) [Covered D] (hz : Nonzero D) :
    G.euler D = euler hz (covered_acyclic D) (covered_balanced D) :=
  KroneckerHomologyHomeomorphism.euler_eq (scopedComparison G D hz) _ _

theorem scoped_positive_iff (D : Datum) [Covered D] (hz : Nonzero D) :
    (Nonempty (G.space D) → 1 ≤ G.euler D) ↔
      (Nonempty (King.moduli D) → 1 ≤ euler hz (covered_acyclic D) (covered_balanced D)) := by
  rw [scoped_euler G D hz]
  exact imp_congr (scopedComparison G D hz).toEquiv.nonempty_congr Iff.rfl

variable {a b : ℕ}

def term (hn : Nonzero (base a b)) (d : (wordCover (base a b)).V →₀ ℕ) : ℤ :=
  if hc : Compatible (base a b) d then
    euler (support_nonzero hn hc)
      (KroneckerPublishedCoverGates.cover_acyclic _ _ (base_acyclic a b))
      (KroneckerPublishedCoverGates.cover_balanced _ _ (base_balanced a b) hc)
  else 0

theorem term_eq (hn : Nonzero (base a b)) (d : (wordCover (base a b)).V →₀ ℕ) :
    KroneckerScopedModuli.localizationTerm G a b d = term hn d := by
  unfold KroneckerScopedModuli.localizationTerm term
  split
  · rename_i hc
    have := coverCovered a b d hc
    exact scoped_euler G _ (support_nonzero hn hc)
  · rfl

theorem localization_iff (hn : Nonzero (base a b))
    (r : Class (base a b) → (wordCover (base a b)).V →₀ ℕ) :
    (G.euler (base a b) = ∑ᶠ q, KroneckerScopedModuli.localizationTerm G a b (r q)) ↔
    (euler hn (base_acyclic a b) (base_balanced a b) = ∑ᶠ q, term hn (r q)) := by
  have he : (fun q => KroneckerScopedModuli.localizationTerm G a b (r q)) =
      (fun q => term hn (r q)) := funext fun q => term_eq G hn (r q)
  rw [scoped_euler G _ hn,he]

end Reineke.Acyclic
