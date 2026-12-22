import KroneckerReinekeWeilGeometry
import KroneckerManuscriptTarget

/-! The projection defined directly by evaluation and the family
of complex stable moduli used by the manuscript transfer theorem.

For the stable projection of Reineke (2008), Proposition 3.5 and §3.5,
`analytic_projection` gives an open quotient with orbit fibres and
`principal_projection` gives local trivializations in the analytic
topology. These conclusions concern stable complex points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.ProjPoints
open KroneckerPublishedModuli Reineke.Coordinates Topology KroneckerRingQuiverFamilies
variable {D : Datum}

def project (hz : Nonzero D) (hb : Balanced D) (M : Matrices D) : stablePoints D :=
  let v := Expansion.visible hz hb
  ⟨⟨King.morphism M (v M),King.over_complex M (v M)⟩,
    (King.prime_iff hz hb v (Expansion.separates hz hb) _).mpr ⟨King.projection v M,rfl⟩⟩

theorem project_eq (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    project hz hb = (presentation hz ha hb).project := by
  funext M
  apply Subtype.ext
  exact (evaluation hz ha hb M).symm
/-- §2.1. The analytic projection is an open quotient with the stable orbits as fibers. -/
theorem analytic_projection (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    IsOpenQuotientMap (project hz hb) ∧
    ∀ M N, project hz hb M = project hz hb N ↔
      ∃ g : Gauge D.dimension ℂ, gauge D.source D.target D.dimension g M.val = N.val := by
  rw [project_eq hz ha hb]
  exact ⟨(principal hz ha hb).1,(presentation hz ha hb).fibers⟩
/-- Supplement to §2.1. The stable projection is locally a principal bundle. -/
theorem principal_projection (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    Bundle.Principal D (project hz hb) := by
  rw [project_eq hz ha hb]
  exact principal hz ha hb

open KroneckerManuscriptTarget KroneckerAllMPublishedDatum

def family : ModuliFamily :=
  ⟨fun m a b => geometry.space (datum m a b),
   fun m a b => geometry.admissible (datum m a b)⟩

theorem family_space (m : ℕ) {a b : ℕ} (h : 0 < a+b) :
    family.space m a b = stablePoints (datum m a b) :=
  space_eq (Kronecker.nonzero m h) (acyclic m a b) (balanced m a b)

theorem family_presentations :
    ∀ m, 3 ≤ m → ∀ a b, 0 < a → 0 < b → Nat.Coprime a b →
      Nonempty (Presentation (datum m a b) (family.space m a b)) :=
  fun m _ a b _ _ _ => ⟨geometry.presentation (datum m a b)⟩

end Reineke.ProjPoints
