import StableLocusOpen
import StableQuotientTopology
import Mathlib.Topology.Compactness.LocallyCompact

/-!
The stable locus is locally closed. For finite vertex and arrow types, it and
the existing stable orbit quotient are locally compact in their actual
topologies. This does not construct a semialgebraic quotient model.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler KroneckerCanonicalStableOrbit
open KroneckerFiniteQuiverHom

variable {V A : Type} [Fintype V] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)

theorem isLocallyClosed_stableLocus :
    IsLocallyClosed {M : Family s t d ℂ | Stable θ (toRepresentation s t d M)} :=
  (isOpen_stableLocus s t d θ).isLocallyClosed

variable [Fintype A]

theorem stableFamily_locallyCompactSpace : LocallyCompactSpace (StableFamily s t d θ) := by
  let : LocallyCompactSpace (Family s t d ℂ) :=
    inferInstanceAs (LocallyCompactSpace
      (∀ a : A, Fin (d (t a)) → Fin (d (s a)) → ℂ))
  exact (isOpen_stableLocus s t d θ).locallyCompactSpace

theorem stableOrbit_locallyCompactSpace : LocallyCompactSpace (space s t d θ) := by
  let := stableFamily_locallyCompactSpace s t d θ
  exact (isOpenQuotientMap_project s t d θ).locallyCompactSpace

end KingDimcaExperiment

#print axioms KingDimcaExperiment.isLocallyClosed_stableLocus
#print axioms KingDimcaExperiment.stableOrbit_locallyCompactSpace
