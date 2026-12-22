import RealSemialgebraic
import DefinableOrbitModelTopology
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected
import Mathlib.Topology.Connected.Clopen

/-! Section 2.1. The stable quotient has finitely many connected components.
The proof uses the finite connected partition of the real stable locus from
TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected and the continuous
surjection to the quotient. -/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology
open KroneckerStableOrbitEuler KroneckerCanonicalStableOrbit

theorem isConnected_subtype_preimage {X : Type} [TopologicalSpace X]
    {S C : Set X} (hC : IsConnected C) (hCS : C ⊆ S) :
    IsConnected ((Subtype.val : S → X) ⁻¹' C) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hC.nonempty
    exact ⟨⟨x, hCS hx⟩, hx⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCS]
    exact hC.isPreconnected

/-- Every continuous image of a real semialgebraic set has only finitely
many connected components. The target need not itself have real coordinates. -/
theorem finite_connectedComponents_of_semialgebraic_surjection
    {σ : Type} [Finite σ] {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    {Y : Type} [TopologicalSpace Y] (f : S → Y)
    (hf : Continuous f) (hsurj : Function.Surjective f) :
    Finite (ConnectedComponents Y) := by
  classical
  obtain ⟨C, hC, _, hconnected, hcover⟩ := hS.exists_finite_isConnected_partition
  have hsub : ∀ c ∈ C, c ⊆ S := by
    intro c hc x hx
    rw [← hcover]
    exact mem_sUnion_of_mem hx hc
  let center : ∀ c : C, c.val := fun c =>
    ⟨(hconnected c.val c.property).1.nonempty.choose,
      (hconnected c.val c.property).1.nonempty.choose_spec⟩
  let p : C → S := fun c => ⟨(center c).val, hsub c.val c.property (center c).property⟩
  let : Finite C := hC.to_subtype
  apply Finite.of_surjective (fun c : C => ConnectedComponents.mk (f (p c)))
  intro z
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe z
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x.val ∈ ⋃₀ C := hcover.symm ▸ x.property
  obtain ⟨c, hc, hxc⟩ := mem_sUnion.mp hx
  refine ⟨⟨c, hc⟩, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  have hconn := (isConnected_subtype_preimage (hconnected c hc).1 (hsub c hc)).image
    f hf.continuousOn
  apply hconn.subset_connectedComponent (mem_image_of_mem f hxc)
  exact mem_image_of_mem f (center ⟨c, hc⟩).property

theorem finite_connectedComponents_semialgebraic
    {σ : Type} [Finite σ] {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    Finite (ConnectedComponents S) :=
  finite_connectedComponents_of_semialgebraic_surjection hS id continuous_id
    Function.surjective_id

variable {V A : Type} [Fintype V] [Fintype A]
  (s t : A → V) (d : V → ℕ) (θ : V → ℤ)

theorem stableFamily_finite_connectedComponents :
    Finite (ConnectedComponents (StableFamily s t d θ)) :=
  finite_connectedComponents_of_semialgebraic_surjection
    (realStableLocus_isSemialgebraic s t d θ) (stableRealHomeomorph s t d θ)
    (stableRealHomeomorph s t d θ).continuous (stableRealHomeomorph s t d θ).surjective

/-- This is finiteness for the production quotient, not an assumed model. -/
theorem stableOrbit_finite_connectedComponents :
    Finite (ConnectedComponents (space s t d θ)) :=
  finite_connectedComponents_of_semialgebraic_surjection
    (realStableLocus_isSemialgebraic s t d θ)
    (project s t d θ ∘ stableRealHomeomorph s t d θ)
    ((project_continuous s t d θ).comp (stableRealHomeomorph s t d θ).continuous)
    ((project_surjective s t d θ).comp (stableRealHomeomorph s t d θ).surjective)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.finite_connectedComponents_of_semialgebraic_surjection
#print axioms KingDimcaExperiment.finite_connectedComponents_semialgebraic
#print axioms KingDimcaExperiment.stableFamily_finite_connectedComponents
#print axioms KingDimcaExperiment.stableOrbit_finite_connectedComponents
