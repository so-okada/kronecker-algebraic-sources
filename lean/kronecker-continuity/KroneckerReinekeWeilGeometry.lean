import KroneckerReinekeWeilStableBundle
import KroneckerReinekeAcyclicCovers

/-! The analytic models in the general and scoped geometry interfaces.
The total interfaces require a value even outside the theorem's hypotheses.
Every compatible term of the localization sum lies within those hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.ProjPoints
open KroneckerPublishedModuli KroneckerOrdinarySingularEuler Topology Reineke.Coordinates KroneckerRingQuiverFamilies
open KroneckerCanonicalStableOrbit KroneckerApplicationScope
attribute [local instance] Classical.propDecidable Classical.decEq
variable {D : Datum}

def model (D : Datum) : Σ Y : TopCat.{0}, Presentation D Y :=
  if h : Nonzero D ∧ Acyclic D ∧ Balanced D then
    ⟨stablePoints D,presentation h.1 h.2.1 h.2.2⟩
  else
    ⟨canonical D,project D.source D.target D.dimension D.weight,
      isQuotientMap_quotient_mk',project_eq_iff _ _ _ _⟩

def geometry : Geometry where
  space D := (model D).1
  presentation D := (model D).2
  admissible D := (euler_transfer (model D).2 (canonical_finite D)).choose

def scopedGeometry : KroneckerScopedModuli.Geometry where
  space := geometry.space
  presentation D _ := geometry.presentation D
  admissible D _ := geometry.admissible D

theorem model_eq (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    model D = ⟨stablePoints D,presentation hz ha hb⟩ := by
  unfold model
  rw [dite_eq_left (show Nonzero D ∧ Acyclic D ∧ Balanced D from ⟨hz,ha,hb⟩)]

theorem space_eq (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    geometry.space D = stablePoints D := congrArg Sigma.fst (model_eq hz ha hb)

theorem scoped_space (D : Datum) [Covered D] (hz : Nonzero D) :
    scopedGeometry.space D = stablePoints D :=
  space_eq hz (KroneckerApplicationScope.covered_acyclic D)
    (KroneckerCitedGeometry.covered_balanced D)

theorem geometry_principal (hz : Nonzero D) :
    Bundle.Principal D (geometry.presentation D).project :=
  Bundle.principal _ hz

def chi (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) : ℤ :=
  ordinaryEuler (stablePoints D) (euler_comparison hz ha hb).choose

variable (G : Geometry)
def identify (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    G.space D ≃ₜ stablePoints D := (G.comparison D).symm.trans (comparison hz ha hb)

theorem euler_eq (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    G.euler D = chi hz ha hb :=
  KroneckerHomologyHomeomorphism.euler_eq (identify G hz ha hb) _ _

def term (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (d : (wordCover D).V →₀ ℕ) : ℤ :=
  if hc : Compatible D d then
    chi (Acyclic.support_nonzero hz hc)
      (KroneckerPublishedCoverGates.cover_acyclic D d ha)
      (KroneckerPublishedCoverGates.cover_balanced D d hb hc)
  else 0

theorem term_eq (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (d : (wordCover D).V →₀ ℕ) :
    localizationTerm G D d = term hz ha hb d := by
  unfold localizationTerm term
  split
  · exact euler_eq G _ _ _
  · rfl

theorem localization_iff (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (r : Class D → (wordCover D).V →₀ ℕ) :
    (G.euler D = ∑ᶠ q, localizationTerm G D (r q)) ↔
      (chi hz ha hb = ∑ᶠ q, term hz ha hb (r q)) := by
  have he : (fun q => localizationTerm G D (r q)) =
      (fun q => term hz ha hb (r q)) := funext fun q => term_eq G hz ha hb (r q)
  rw [euler_eq G hz ha hb,he]

theorem positive_iff (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    (Nonempty (G.space D) → 1 ≤ G.euler D) ↔
      (Nonempty (stablePoints D) → 1 ≤ chi hz ha hb) := by
  rw [euler_eq G hz ha hb]
  exact imp_congr (identify G hz ha hb).toEquiv.nonempty_congr Iff.rfl

end Reineke.ProjPoints
