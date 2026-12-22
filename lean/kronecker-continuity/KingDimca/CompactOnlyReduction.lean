import CompactDeletion
import PuncturedPolyhedron

/-!
# Reduction to the compact case

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerOrdinarySingularEuler

/-- A finite abstract triangulation of a single compact semialgebraic set.
There is no prescribed subspace or marked point. -/
def CompactTriangulation : Prop :=
  ∀ (J : Type) [Fintype J] (Z : Set (J → ℝ)), IsCompact Z → TauCeti.IsSemialgebraic Z →
    ∃ ι : Type, ∃ _ : Fintype ι, ∃ K : PreAbstractSimplicialComplex ι,
      Nonempty (Z ≃ₜ polyhedralCarrier K)

def punctureHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (p : X) : ({p}ᶜ : Set X) ≃ₜ ({e p}ᶜ : Set Y) :=
  e.subtype (fun x => show x ≠ p ↔ e x ≠ e p from not_congr e.injective.eq_iff.symm)

theorem closed_semialgebraic_admissible (ht : CompactTriangulation)
    {σ : Type} [Fintype σ] {Y : Set (σ → ℝ)} (hy : IsClosed Y)
    (hs : TauCeti.IsSemialgebraic Y) : Admissible (TopCat.of Y) := by
  obtain ⟨J, hj, Z, hk, hz, h⟩ := compact_or_punctured hy hs
  obtain ⟨ι, hι, K, ⟨e⟩⟩ := ht J Z hk hz
  rcases h with h | ⟨p, h⟩
  · obtain ⟨u⟩ := h
    exact admissible_of_homotopyEquiv (Y := TopCat.of (polyhedralCarrier K)) (u.trans e).toHomotopyEquiv
      (polyhedralCarrier_admissible K)
  · obtain ⟨u⟩ := h
    exact admissible_of_homotopyEquiv (Y := TopCat.of ({e p}ᶜ : Set (polyhedralCarrier K)))
      (u.trans (punctureHomeomorph e p)).toHomotopyEquiv
      (punctured_polyhedron_admissible K (e p))

theorem realization_of_compactTriangulation (ht : CompactTriangulation)
    (D : KroneckerPublishedModuli.Datum) :
    Nonempty (KroneckerScopedRealization.Realization D) := by
  obtain ⟨J, hj, Y, hy, hs, ⟨e⟩⟩ :=
    semialgebraic_quotient D.source D.target D.dimension D.weight
  let u : KroneckerPublishedModuli.canonical D ≃ₜ Y := e
  exact ⟨{ space := KroneckerPublishedModuli.canonical D
           presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
           admissible := admissible_of_homotopyEquiv (Y := TopCat.of Y) u.toHomotopyEquiv
             (closed_semialgebraic_admissible ht hy hs) }⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.punctureHomeomorph
#print axioms KingDimcaExperiment.closed_semialgebraic_admissible
#print axioms KingDimcaExperiment.realization_of_compactTriangulation
