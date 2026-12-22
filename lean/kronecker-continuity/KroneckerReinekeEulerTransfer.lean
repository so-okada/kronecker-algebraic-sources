import KroneckerReinekeCoordinates
import KingDimcaProof

/-! The two Euler lemmas used from StableDescent and AlgebraicReduction
in the Reineke experiment. The production presentation already provides
the homeomorphism from the stable orbit quotient. -/

noncomputable section
set_option autoImplicit false

namespace Reineke
open KroneckerPublishedModuli KroneckerOrdinarySingularEuler

theorem euler_transfer {D : Datum} {Y : TopCat.{0}} (Q : Presentation D Y)
    (h : Admissible (canonical D)) :
    ∃ hY : Admissible Y, ordinaryEuler (canonical D) h = ordinaryEuler Y hY :=
  ⟨KroneckerHomologyHomeomorphism.admissible_transfer Q.comparison.symm h,
    KroneckerHomologyHomeomorphism.euler_eq Q.comparison _ _⟩

theorem Coordinates.canonical_finite (D : Datum) : Admissible (canonical D) := by
  obtain ⟨R⟩ := KingDimcaExperiment.stable_quotient_realization D
  exact R.canonicalAdmissible

end Reineke
