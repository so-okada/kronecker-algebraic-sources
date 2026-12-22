import KroneckerScopedCanonicalGeometry
import KingDimcaProof

/-!
Finite rational singular homology of the canonical stable orbit quotient.
See ../KING-DIMCA.md for both realization statements and proof provenance.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerCitedGeometry
open KroneckerPublishedModuli KroneckerApplicationScope
open KroneckerScopedRealization KroneckerScopedCanonicalGeometry

/-- The stable orbit quotient has a realization for every datum. We keep the
acyclic and balanced hypotheses for the scoped and bipartite callers. -/
theorem king_dimca_realization (D : Datum) :
    Acyclic D → Balanced D → Nonempty (Realization D) :=
  KingDimcaExperiment.king_dimca_realization D

theorem covered_balanced (D : Datum) [Covered D] : Balanced D := by
  rcases covered_cases D with ⟨m,a,b,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,d,hc,rfl⟩
  · exact KroneckerAllMPublishedDatum.balanced m a b
  · exact KroneckerWeistApplicationGates.base_balanced a b
  · exact KroneckerWeistApplicationGates.cover_balanced a b d
      ((KroneckerWeistApplicationGates.compatible_dictionary a b d).mp hc)

/-- Transport finite homology directly to the canonical quotient. -/
theorem canonicalFinite : CanonicalFinite := by
  intro D hD
  obtain ⟨R⟩ := king_dimca_realization D (covered_acyclic D) (covered_balanced D)
  exact R.canonicalAdmissible

/-- Finite homology of any presented space follows from the canonical
quotient proof and the topology specified by the presentation. -/
theorem admissible_of_presentation {D : Datum} [Covered D] {Y : TopCat.{0}}
    (p : Presentation D Y) : KroneckerOrdinarySingularEuler.Admissible Y :=
  KroneckerHomologyHomeomorphism.admissible_transfer p.comparison.symm (canonicalFinite D)

/-- Canonical geometry on the covered data. -/
def geometry : KroneckerScopedModuli.Geometry := canonicalGeometry canonicalFinite

theorem actual_space (D : Datum) : geometry.space D = canonical D := rfl

end KroneckerCitedGeometry
#print axioms KroneckerCitedGeometry.king_dimca_realization
#print axioms KroneckerCitedGeometry.canonicalFinite
#print axioms KroneckerCitedGeometry.actual_space
