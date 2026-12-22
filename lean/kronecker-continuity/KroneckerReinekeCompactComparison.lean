import KroneckerReinekeCoordinates
import KingWalterCompact
import Mathlib.Topology.Maps.OpenQuotient

/-! Compact representatives determine the topology of a Hausdorff orbit image.
Gauge saturation makes every quotient presentation open.

This is the topological step in the stable comparison of §2.1.
The proof uses compact representatives from the King–Walter experiment.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke
open Topology Set KroneckerPublishedModuli KroneckerStableOrbitEuler
open KroneckerOrdinarySingularEuler

variable {D : Datum} {Y : TopCat.{0}}

/-- The image of a compact set of representatives under a continuous
invariant surjection onto a Hausdorff space detects the topology. -/
theorem compact_quotient [T2Space Y] (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) {p : Matrices D → Y} (hp : Continuous p)
    (hv : Invariant p) (hs : Function.Surjective p) : IsQuotientMap p := by
  obtain ⟨K,hK,hst,hm⟩ := KingWalterExperiment.compact_representatives D ha hb hi
  let f : K → Matrices D := fun x => ⟨x.val,hst _ x.property⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  have hsur : Function.Surjective (p ∘ f) := by
    intro y
    obtain ⟨M,rfl⟩ := hs y
    obtain ⟨g,hg⟩ := hm M.val M.property
    exact ⟨⟨_,hg⟩, hv M g⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc := hp.comp hf
  have hq : IsQuotientMap (p ∘ f) := hc.isClosedMap.isQuotientMap hc hsur
  rw [isQuotientMap_iff]
  refine ⟨.of_isOpen_preimage_iff_isOpen fun W => ⟨fun h => ?_, fun h => h.preimage hp⟩, hs⟩
  exact hq.isOpen_preimage.mp (h.preimage hf)

theorem presentation_open (D : Datum) {Y : TopCat.{0}} (P : Presentation D Y) :
    IsOpenMap P.project := by
  intro U hu
  apply P.quotient.isOpen_preimage.mp
  let q := KroneckerCanonicalStableOrbit.project D.source D.target D.dimension D.weight
  have he : P.project ⁻¹' (P.project '' U) = q ⁻¹' (q '' U) := by
    ext M
    change (∃ N ∈ U, P.project N = P.project M) ↔ ∃ N ∈ U, q N = q M
    simp only [P.fibers, q, KroneckerCanonicalStableOrbit.project_eq_iff]
    rfl
  rw [he]
  exact (KingDimcaExperiment.isOpen_project D.source D.target D.dimension D.weight U hu).preimage
    (KroneckerCanonicalStableOrbit.project_continuous _ _ _ _)

namespace Coordinates

def Separates (D : Datum) : Prop :=
  ∀ M N : Matrices D, ¬ orbitRel D.source D.target D.dimension D.weight M N →
    ∃ r : Ratio D, readForm r.den M ≠ 0 ∧ readForm r.den N ≠ 0 ∧
      readForm r.num M / readForm r.den M ≠ readForm r.num N / readForm r.den N

end Coordinates
end Reineke
