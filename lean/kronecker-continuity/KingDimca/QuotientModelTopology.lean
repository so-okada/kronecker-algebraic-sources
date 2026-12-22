import StableQuotientTopology
import Mathlib.Topology.Bases
import Mathlib.Topology.Homeomorph.Defs

/-!
Ordinary topology of a model whose fibers are the actual stable orbits.
Identification tested on complements of images of basis opens suffices to make
the model map open. Thus a definable-identification theorem can be used without
silently substituting its topology for the production quotient topology.

The test family is an explicit parameter. This file does not assert existence
of a semialgebraic model or prove definability of its basis-image complements.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology TopologicalSpace
open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler KroneckerCanonicalStableOrbit

theorem isOpenMap_of_basis_identification {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y)
    (B : Set (Set X)) (hB : IsTopologicalBasis B) (tests : Set (Set Y))
    (htest : ∀ U ∈ B, (q '' U)ᶜ ∈ tests)
    (hidentify : ∀ C ∈ tests, IsClosed (q ⁻¹' C) → IsClosed C)
    (hsaturate : ∀ U ∈ B, IsOpen (q ⁻¹' (q '' U))) : IsOpenMap q := by
  apply hB.isOpenMap_iff.mpr
  intro U hU
  apply isClosed_compl_iff.mp
  apply hidentify _ (htest U hU)
  simpa only [Set.preimage_compl] using (hsaturate U hU).isClosed_compl

variable {V A : Type} [Fintype V] [Fintype A]
  (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
  {Y : Type} [TopologicalSpace Y]

omit [TopologicalSpace Y] in
theorem model_saturation (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (U : Set (StableFamily s t d θ)) :
    q ⁻¹' (q '' U) = project s t d θ ⁻¹' (project s t d θ '' U) := by
  ext M
  constructor
  · rintro ⟨N, hN, hNM⟩
    exact ⟨N, hN, (project_eq_iff s t d θ N M).mpr ((hfibers N M).mp hNM)⟩
  · rintro ⟨N, hN, hNM⟩
    exact ⟨N, hN, (hfibers N M).mpr ((project_eq_iff s t d θ N M).mp hNM)⟩

/-- Basis-level identification implies openness for a model of stable orbits. -/
theorem isOpen_orbitClassifyingMap (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (B : Set (Set (StableFamily s t d θ))) (hB : IsTopologicalBasis B)
    (tests : Set (Set Y)) (htest : ∀ U ∈ B, (q '' U)ᶜ ∈ tests)
    (hidentify : ∀ C ∈ tests, IsClosed (q ⁻¹' C) → IsClosed C) : IsOpenMap q := by
  apply isOpenMap_of_basis_identification q B hB tests htest hidentify
  intro U hU
  rw [model_saturation s t d θ q hfibers U]
  exact ((isOpen_project s t d θ) U (hB.isOpen hU)).preimage
    (project_continuous s t d θ)

def orbitModelLift (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N) : space s t d θ → Y :=
  Quotient.lift q (fun M N h => (hfibers M N).mpr h)

omit [TopologicalSpace Y] in
@[simp] theorem orbitModelLift_project (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (M : StableFamily s t d θ) :
    orbitModelLift s t d θ q hfibers (project s t d θ M) = q M := rfl

omit [TopologicalSpace Y] in
theorem orbitModelLift_bijective (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (hq : Function.Surjective q) : Function.Bijective (orbitModelLift s t d θ q hfibers) := by
  constructor
  · intro x y h
    obtain ⟨M, rfl⟩ := project_surjective s t d θ x
    obtain ⟨N, rfl⟩ := project_surjective s t d θ y
    exact (project_eq_iff s t d θ M N).mpr ((hfibers M N).mp h)
  · intro y
    obtain ⟨M, hM⟩ := hq y
    exact ⟨project s t d θ M, hM⟩

/-- The homeomorphism uses exactly the production quotient topology. -/
def orbitModelHomeomorph (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (hcont : Continuous q) (hsurj : Function.Surjective q) (hopen : IsOpenMap q) :
    space s t d θ ≃ₜ Y := by
  let e := Equiv.ofBijective (orbitModelLift s t d θ q hfibers)
    (orbitModelLift_bijective s t d θ q hfibers hsurj)
  apply e.toHomeomorphOfContinuousOpen
  · exact (isOpenQuotientMap_project s t d θ).isQuotientMap.continuous_iff.mpr hcont
  · exact (isOpenQuotientMap_project s t d θ).isOpenMap_iff.mpr hopen

/-- A continuous surjective orbit-classifying model, with the stated basis-image
tests for identification, has the canonical ordinary quotient topology. -/
def orbitModelHomeomorphOfBasisIdentification (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (hcont : Continuous q) (hsurj : Function.Surjective q)
    (B : Set (Set (StableFamily s t d θ))) (hB : IsTopologicalBasis B)
    (tests : Set (Set Y)) (htest : ∀ U ∈ B, (q '' U)ᶜ ∈ tests)
    (hidentify : ∀ C ∈ tests, IsClosed (q ⁻¹' C) → IsClosed C) :
    space s t d θ ≃ₜ Y :=
  orbitModelHomeomorph s t d θ q hfibers hcont hsurj
    (isOpen_orbitClassifyingMap s t d θ q hfibers B hB tests htest hidentify)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.isOpen_orbitClassifyingMap
#print axioms KingDimcaExperiment.orbitModelHomeomorphOfBasisIdentification
