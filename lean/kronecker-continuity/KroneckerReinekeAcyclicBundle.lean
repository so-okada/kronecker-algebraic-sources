import KroneckerReinekeExpansionStability
import KroneckerReinekeExpansionOrbit
import KroneckerReinekeExpansionForms
import KroneckerReinekeKroneckerBundle

/-! Principal bundles on the analytic stable semi-invariant Proj for
all finite acyclic quivers. The algebraic separation step works even
in the presence of oriented cycles.

The expansion supplies the hypotheses of `King.effective_iff` for the
stable case of King (1994), Proposition 3.1. For the stable projection
in Reineke (2008), Proposition 3.5 and §3.5, `Acyclic.principal` gives
equivariant local products in the analytic topology. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Expansion
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open Reineke.Bipartite
attribute [local instance] Classical.decEq

open Reineke.Coordinates
variable {D : Datum} (hz : Nonzero D) (hb : Balanced D)

def packed (hz : Nonzero D) (hb : Balanced D) (M : Matrices D) :
    Matrices (Expansion.target D) := ⟨pack D M.val,stable hz hb M.property⟩

theorem read_restrict {n : ℕ} (hz : Nonzero D) (hb : Balanced D)
    (M : Matrices D) (f : Form (Expansion.target D) n) :
    readForm (restrictForm D hb f) M = readForm f (packed hz hb M) :=
  eval_restrict D M.val f.poly

include hz hb

theorem visible (M : Matrices D) : King.Visible M := by
  obtain ⟨n,hn,f,hf⟩ := Kronecker.visible (packed hz hb M)
  exact ⟨_,Nat.mul_pos (positive D hz) hn,restrictForm D hb f,
    fun he => hf ((read_restrict hz hb M f).symm.trans he)⟩

theorem separates : SeparatesSemistable D := by
  intro M A hA ho
  obtain ⟨r,hd,hz',hn⟩ := Kronecker.separates (number D) (total (L D)) (total (R D))
    (packed hz hb M) (pack D A) (semi hz hb hA)
    (fun H => ho (reflect_orbit D H))
  refine ⟨⟨_,Nat.mul_pos (positive D hz) r.positive,
    restrictForm D hb r.num,restrictForm D hb r.den⟩,?_,?_,?_⟩
  · exact fun he => hd ((read_restrict hz hb M r.den).symm.trans he)
  · exact (read_restrict hz hb M r.num).trans hz'
  · change value (D := D) (restrictPoly D r.num.poly) A ≠ 0
    rw [eval_restrict]
    exact hn

theorem effective (M : Ambient D) :
    Stable D.weight (Bipartite.rep D M) ↔ King.EffectiveStable (D := D) M :=
  King.effective_iff hz hb (visible hz hb) (separates hz hb) M

end Reineke.Expansion

namespace Reineke.Acyclic
open KroneckerPublishedModuli KroneckerOrdinarySingularEuler KroneckerRingQuiverFamilies
open Reineke.Coordinates Topology
variable {D : Datum}

def identify (hz : Nonzero D) (hb : Balanced D) :
    King.stableSpace D ≃ₜ King.moduli D := by
  apply Homeomorph.setCongr
  ext x
  exact ⟨fun h => (King.prime_iff hz hb (Expansion.visible hz hb) (Expansion.separates hz hb) x).mpr
    ⟨⟨x,h⟩,rfl⟩,by
      intro h
      obtain ⟨y,rfl⟩ := (King.prime_iff hz hb (Expansion.visible hz hb)
        (Expansion.separates hz hb) x).mp h
      exact (show King.stableSet D from y).property⟩

def presentation (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    Presentation D (King.moduli D) :=
  let P := semistablePresentation ha hb (Expansion.separates hz hb)
  let Q := King.presentation_of_coordinates (Expansion.visible hz hb) P.quotient P.fibers
  let e := identify hz hb
  { project := e ∘ Q.project
    quotient := e.isQuotientMap.comp Q.quotient
    fibers := fun M N => e.injective.eq_iff.trans (Q.fibers M N) }

def underlying (x : King.moduli D) : King.analytic D :=
  (show {x : King.analytic D | King.StablePrime x} from x).val

theorem projection_eval (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (M : Matrices D) :
    underlying ((presentation hz ha hb).project M) = King.evaluate M (Expansion.visible hz hb M) :=
  rfl

theorem principal (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    Bundle.Principal D (presentation hz ha hb).project :=
  Bundle.principal _ hz

theorem analytic_projection (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    IsOpenQuotientMap (presentation hz ha hb).project ∧
    ∀ M N, (presentation hz ha hb).project M = (presentation hz ha hb).project N ↔
      ∃ g : Gauge D.dimension ℂ, gauge D.source D.target D.dimension g M.val = N.val :=
  ⟨(principal hz ha hb).1,(presentation hz ha hb).fibers⟩

def comparison (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    canonical D ≃ₜ King.moduli D := KroneckerPublishedModuli.Presentation.comparison (presentation hz ha hb)

theorem comparison_eval (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (M : Matrices D) :
    underlying (comparison hz ha hb (KroneckerCanonicalStableOrbit.project
      D.source D.target D.dimension D.weight M)) = King.evaluate M (Expansion.visible hz hb M) :=
  projection_eval hz ha hb M

theorem euler_comparison (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    ∃ H : Admissible (King.moduli D),
      ordinaryEuler (canonical D) (canonical_finite D) =
        ordinaryEuler (King.moduli D) H :=
  euler_transfer (presentation hz ha hb) (canonical_finite D)

end Reineke.Acyclic
