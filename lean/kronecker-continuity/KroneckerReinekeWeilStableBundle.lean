import KroneckerReinekeWeilProjTopology
import KroneckerReinekeAcyclicBundle

/-! The stable locus in the space of complex scheme morphisms carries
the principal bundle whose projection is semi-invariant evaluation.

Compare Reineke (2008), §3.5, for the stable quotient. We use the
analytic topology on complex points from the adapted AxiomMath/Weil
modules in ../vendor/axiommath-weil. See ../REINEKE.md for the comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.ProjPoints
open KroneckerPublishedModuli KroneckerOrdinarySingularEuler Reineke.Coordinates Topology
variable {D : Datum}

def stablePoints (D : Datum) : TopCat.{0} :=
  TopCat.of {p : Points D // King.StablePrime (forget p)}

def stableEquiv (D : Datum) : stablePoints D ≃ₜ King.moduli D :=
  (homeomorph D).subtype (p := fun p => King.StablePrime (forget p))
    (q := King.StablePrime) (fun _ => Iff.rfl)

def presentation (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    Presentation D (stablePoints D) :=
  let P := Acyclic.presentation hz ha hb
  let e := (stableEquiv D).symm
  { project := e ∘ P.project
    quotient := e.isQuotientMap.comp P.quotient
    fibers := fun M N => e.injective.eq_iff.trans (P.fibers M N) }

def pointOf (x : stablePoints D) : Points D :=
  (show {p : Points D // King.StablePrime (forget p)} from x).val

theorem evaluation (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) (M : Matrices D) :
    pointOf ((presentation hz ha hb).project M) =
      (⟨King.morphism M (Expansion.visible hz hb M),
        King.over_complex M (Expansion.visible hz hb M)⟩ : Points D) := by
  apply forget_injective D
  change Acyclic.underlying (stableEquiv D ((stableEquiv D).symm
    ((Acyclic.presentation hz ha hb).project M))) = King.evaluate M (Expansion.visible hz hb M)
  rw [Homeomorph.apply_symm_apply]
  exact Acyclic.projection_eval hz ha hb M

theorem principal (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    Bundle.Principal D (presentation hz ha hb).project :=
  Bundle.principal _ hz

def comparison (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    canonical D ≃ₜ stablePoints D := KroneckerPublishedModuli.Presentation.comparison (presentation hz ha hb)

theorem comparison_eval (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (M : Matrices D) :
    (pointOf (comparison hz ha hb (KroneckerCanonicalStableOrbit.project
      D.source D.target D.dimension D.weight M))).hom =
      King.morphism M (Expansion.visible hz hb M) :=
  congrArg (fun p : Points D => p.hom) (evaluation hz ha hb M)

theorem euler_comparison (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D) :
    ∃ H : Admissible (stablePoints D),
      ordinaryEuler (canonical D) (canonical_finite D) =
        ordinaryEuler (stablePoints D) H :=
  euler_transfer (presentation hz ha hb) (canonical_finite D)

end Reineke.ProjPoints
