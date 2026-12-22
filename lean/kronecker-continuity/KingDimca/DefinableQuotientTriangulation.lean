import DefinableOrbitModelTopology
import FiniteGeometricTriangulation

/-!
Assemble the two explicit geometric inputs into the exact production
realization. Neither input is asserted to exist: the quotient map must satisfy
its stated definability and identification properties, and its target must
have the stated finite geometric triangulation.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open scoped KingDimcaExperiment

/-- No homology hypothesis is included among the inputs. The actual singular
homology conclusion follows from the proved finite-triangulation theorem. -/
def realizationOfDefinableQuotientTriangulation
    (D : KroneckerPublishedModuli.Datum) {β : Type} [Fintype β] (Y : Set (β → ℝ))
    (q : StableFamily D.source D.target D.dimension D.weight → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel D.source D.target D.dimension D.weight M N)
    (hcont : Continuous q) (hsurj : Function.Surjective q)
    (hY : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring Y)
    (hq : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
      (realMapGraph (q ∘ stableRealHomeomorph D.source D.target D.dimension D.weight)))
    (hidentify : ∀ C : Set Y, realDefinableIn Y C → IsClosed (q ⁻¹' C) → IsClosed C)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (G : Set (Finset E))
    (hG : G.Finite) (hGK : G ⊆ K.faces)
    (e : Y ≃ₜ (⋃ T ∈ G, openGeometricSimplex T)) :
    KroneckerScopedRealization.Realization D :=
  realizationOfFiniteGeometricTriangulation D K G hG hGK
    ((orbitModelHomeomorphOfRealDefinableIdentification
      D.source D.target D.dimension D.weight q hfibers hcont hsurj hY hq hidentify).trans e)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.realizationOfDefinableQuotientTriangulation
