import StableOrbitClosed
import KroneckerStableMatrixKernelCover
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff

/-!
The canonical stable orbit projection is open, and its quotient is Hausdorff.
These are properties of the existing quotient topology. They do not assert
the existence of a semialgebraic model.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology
open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler KroneckerCanonicalStableOrbit

variable {V A : Type} [Fintype V] [Fintype A]
  (s t : A → V) (d : V → ℕ) (θ : V → ℤ)

/-- The saturation of a subset is the union of its gauge translates. -/
theorem project_saturation (U : Set (StableFamily s t d θ)) :
    project s t d θ ⁻¹' (project s t d θ '' U) =
      ⋃ g : Gauge d ℂ, KroneckerGaugeStableHomeomorphism.homeomorph s t d θ g '' U := by
  ext M
  constructor
  · rintro ⟨N, hN, hNM⟩
    obtain ⟨g, hg⟩ := (project_eq_iff s t d θ N M).mp hNM
    exact mem_iUnion.mpr ⟨g, N, hN, Subtype.ext hg⟩
  · intro hM
    obtain ⟨g, N, hN, hNM⟩ := mem_iUnion.mp hM
    refine ⟨N, hN, (project_eq_iff s t d θ N M).mpr ⟨g, ?_⟩⟩
    exact congrArg Subtype.val hNM

theorem isOpen_project : IsOpenMap (project s t d θ) := by
  intro U hU
  have hq : IsQuotientMap (project s t d θ) := isQuotientMap_quotient_mk'
  apply hq.isOpen_preimage.mp
  rw [project_saturation]
  exact isOpen_iUnion fun g =>
    (KroneckerGaugeStableHomeomorphism.homeomorph s t d θ g).isOpenMap U hU

theorem isOpenQuotientMap_project : IsOpenQuotientMap (project s t d θ) :=
  ⟨project_surjective s t d θ, project_continuous s t d θ, isOpen_project s t d θ⟩

/-- Hausdorff separation follows from the actual closed orbit relation and
the openness of the actual quotient projection. -/
theorem stableOrbit_t2Space : T2Space (space s t d θ) := by
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_project s t d θ)).mpr
  have heq : {p : StableFamily s t d θ × StableFamily s t d θ |
      project s t d θ p.1 = project s t d θ p.2} =
      {p : StableFamily s t d θ × StableFamily s t d θ | orbitRel s t d θ p.1 p.2} := by
    ext p
    exact project_eq_iff s t d θ p.1 p.2
  rw [heq]
  exact isClosed_orbitRel s t d θ

end KingDimcaExperiment

#print axioms KingDimcaExperiment.isOpenQuotientMap_project
#print axioms KingDimcaExperiment.stableOrbit_t2Space
