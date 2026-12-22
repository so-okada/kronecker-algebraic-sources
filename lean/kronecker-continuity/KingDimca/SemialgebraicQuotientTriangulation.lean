import RealSemialgebraic
import DefinableQuotientTriangulation

/-!
Connect Tau Ceti's intrinsic semialgebraic predicates to the experiment's
existing real-ring definability interfaces. The reverse direction uses
polynomial zero equations and the proved nonzero-square description of
strict positivity. The final constructor accepts semialgebraic target,
graph, and relative closed-set tests directly.

The quotient map and its finite geometric triangulation are explicit inputs.
Neither is asserted to exist.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open scoped KingDimcaExperiment

/-- Over the actual real field, polynomial positivity is ring-definable using
a nonzero square. Induction over finite Boolean combinations gives the result. -/
theorem realSemialgebraic_ringDefinable {σ : Type} {S : Set (σ → ℝ)}
    (h : TauCeti.IsSemialgebraic S) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring S :=
  TauCeti.IsSemialgebraic.induction
    (fun p => RealPolynomialComplex.polynomial_zero_definable p)
    (fun p => polynomial_pos_definable p)
    (fun _ _ ih => ih.compl)
    (fun _ _ _ _ ihS ihT => ihS.union ihT) h

theorem realSemialgebraic_iff_ringDefinable {σ : Type} {S : Set (σ → ℝ)} :
    TauCeti.IsSemialgebraic S ↔
      (Set.univ : Set ℝ).Definable FirstOrder.Language.ring S :=
  ⟨realSemialgebraic_ringDefinable, realRingDefinable_isSemialgebraic⟩

/-- Relative subsets use their actual ambient images under subtype inclusion. -/
theorem realSemialgebraic_iff_realDefinableIn {σ : Type}
    (X : Set (σ → ℝ)) (U : Set X) :
    TauCeti.IsSemialgebraic (Subtype.val '' U) ↔ realDefinableIn X U :=
  realSemialgebraic_iff_ringDefinable

/-- Semialgebraic quotient and triangulation inputs suffice for the exact
production realization, with no homology assumption. -/
def realizationOfSemialgebraicQuotientTriangulation
    (D : KroneckerPublishedModuli.Datum) {β : Type} [Fintype β] (Y : Set (β → ℝ))
    (q : StableFamily D.source D.target D.dimension D.weight → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel D.source D.target D.dimension D.weight M N)
    (hcont : Continuous q) (hsurj : Function.Surjective q)
    (hY : TauCeti.IsSemialgebraic Y)
    (hq : TauCeti.IsSemialgebraic
      (realMapGraph (q ∘ stableRealHomeomorph D.source D.target D.dimension D.weight)))
    (hidentify : ∀ C : Set Y, TauCeti.IsSemialgebraic (Subtype.val '' C) →
      IsClosed (q ⁻¹' C) → IsClosed C)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (G : Set (Finset E))
    (hG : G.Finite) (hGK : G ⊆ K.faces)
    (e : Y ≃ₜ (⋃ T ∈ G, openGeometricSimplex T)) :
    KroneckerScopedRealization.Realization D :=
  realizationOfDefinableQuotientTriangulation D Y q hfibers hcont hsurj
    (realSemialgebraic_ringDefinable hY) (realSemialgebraic_ringDefinable hq)
    (fun C hC => hidentify C ((realSemialgebraic_iff_realDefinableIn Y C).mpr hC))
    K G hG hGK e

end KingDimcaExperiment

#print axioms KingDimcaExperiment.realSemialgebraic_ringDefinable
#print axioms KingDimcaExperiment.realSemialgebraic_iff_ringDefinable
#print axioms KingDimcaExperiment.realSemialgebraic_iff_realDefinableIn
#print axioms KingDimcaExperiment.realizationOfSemialgebraicQuotientTriangulation
