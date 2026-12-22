import SemialgebraicCompactification
import SemialgebraicQuotientTriangulation

/-!
Reduce the finite-homology input for a possibly noncompact semialgebraic set
to a compatible triangulation of its explicit compact envelope. Compatibility
is an equality of actual point predicates, so the homeomorphism restricts to
the selected open faces. The compact triangulation itself is an input.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerOrdinarySingularEuler KroneckerRingQuiverFamilies KroneckerStableOrbitEuler

/-- Flatten a relative subset without changing its subspace topology. -/
def subsetCarrierHomeomorph {X : Type} [TopologicalSpace X]
    (S C : Set X) (h : S ⊆ C) : S ≃ₜ {x : C // x.val ∈ S} where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- A compatible homeomorphism restricts to the actual indicated subsets. -/
def homeomorphOfCompatibleSubsets {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S C : Set X) (T D : Set Y) (hS : S ⊆ C) (hT : T ⊆ D) (e : C ≃ₜ D)
    (hcompat : ∀ x : C, x.val ∈ S ↔ (e x).val ∈ T) : S ≃ₜ T :=
  (subsetCarrierHomeomorph S C hS).trans
    ((e.subtype hcompat).trans (subsetCarrierHomeomorph T D hT).symm)

variable {σ : Type} (S : Set (σ → ℝ))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compatibility with the bounded image suffices; no boundary-face closure
of the selected family G is required. -/
def homeomorphOfCompactCompatibleTriangulation
    (G : Set (Finset E)) (C : Set E) (hC : (⋃ T ∈ G, openGeometricSimplex T) ⊆ C)
    (e : C ≃ₜ compactEnvelope σ S)
    (hcompat : ∀ x : C, x.val ∈ (⋃ T ∈ G, openGeometricSimplex T) ↔
      (e x).val ∈ boundedImage σ S) : S ≃ₜ (⋃ T ∈ G, openGeometricSimplex T) :=
  (boundedSetHomeomorph σ S).trans
    (homeomorphOfCompatibleSubsets _ C (boundedImage σ S) (compactEnvelope σ S)
      hC subset_closure e hcompat).symm

theorem admissible_of_compactCompatibleTriangulation
    (K : Geometry.SimplicialComplex ℝ E) (G : Set (Finset E)) (hG : G.Finite)
    (hGK : G ⊆ K.faces) (C : Set E) (hC : (⋃ T ∈ G, openGeometricSimplex T) ⊆ C)
    (e : C ≃ₜ compactEnvelope σ S)
    (hcompat : ∀ x : C, x.val ∈ (⋃ T ∈ G, openGeometricSimplex T) ↔
      (e x).val ∈ boundedImage σ S) : Admissible (TopCat.of S) :=
  admissible_of_homotopyEquiv
    (homeomorphOfCompactCompatibleTriangulation S G C hC e hcompat).toHomotopyEquiv
    (finite_openGeometricSimplex_union_admissible K G hG hGK)

/-- The compact-envelope reduction feeds the exact production realization.
The only existence inputs are the semialgebraic quotient and a compatible
finite triangulation of its compact envelope. -/
def realizationOfSemialgebraicQuotientCompactTriangulation
    (D : KroneckerPublishedModuli.Datum) {β : Type} [Fintype β] (Y : Set (β → ℝ))
    (q : StableFamily D.source D.target D.dimension D.weight → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel D.source D.target D.dimension D.weight M N)
    (hcont : Continuous q) (hsurj : Function.Surjective q)
    (hY : TauCeti.IsSemialgebraic Y)
    (hq : TauCeti.IsSemialgebraic
      (realMapGraph (q ∘ stableRealHomeomorph D.source D.target D.dimension D.weight)))
    (hidentify : ∀ B : Set Y, TauCeti.IsSemialgebraic (Subtype.val '' B) →
      IsClosed (q ⁻¹' B) → IsClosed B)
    (K : Geometry.SimplicialComplex ℝ E) (G : Set (Finset E)) (hG : G.Finite)
    (hGK : G ⊆ K.faces) (C : Set E) (hC : (⋃ T ∈ G, openGeometricSimplex T) ⊆ C)
    (e : C ≃ₜ compactEnvelope β Y)
    (hcompat : ∀ x : C, x.val ∈ (⋃ T ∈ G, openGeometricSimplex T) ↔
      (e x).val ∈ boundedImage β Y) : KroneckerScopedRealization.Realization D :=
  realizationOfSemialgebraicQuotientTriangulation D Y q hfibers hcont hsurj hY hq hidentify
    K G hG hGK (homeomorphOfCompactCompatibleTriangulation Y G C hC e hcompat)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.homeomorphOfCompatibleSubsets
#print axioms KingDimcaExperiment.homeomorphOfCompactCompatibleTriangulation
#print axioms KingDimcaExperiment.admissible_of_compactCompatibleTriangulation
#print axioms KingDimcaExperiment.realizationOfSemialgebraicQuotientCompactTriangulation
