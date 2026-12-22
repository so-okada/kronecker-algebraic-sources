import GeometricOpenFaceHomology

/-!
Finite unions of relatively open simplices in a geometric simplicial complex
have finite rational singular homology. Vertices are chosen from the given
finite family, so no finite-vertex hypothesis is imposed on the ambient
complex. Selected faces need not contain their boundary faces.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerOrdinarySingularEuler
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The direct finite-triangulation input, including nonclosed unions and the empty family. -/
theorem finite_openGeometricSimplex_union_admissible
    (K : Geometry.SimplicialComplex ℝ E) (G : Set (Finset E))
    (hG : G.Finite) (hGK : G ⊆ K.faces) :
    Admissible (TopCat.of (⋃ T ∈ G, openGeometricSimplex T)) := by
  let V : Set E := ⋃ T ∈ G, (T : Set E)
  have hV : V.Finite := hG.biUnion (fun T _ => T.finite_toSet)
  let : Fintype V := hV.fintype
  let p : V → E := Subtype.val
  have hp : Function.Injective p := Subtype.val_injective
  let F : Set (Finset V) := {S | S.image p ∈ G}
  have hF : F ⊆ (indexedGeometricComplex K p).faces := fun _ h => hGK h
  have indexed_face (T : Finset E) (hT : T ∈ G) :
      ∃ S : Finset V, S.image p = T := by
    let S : Finset V := Finset.univ.filter (fun v => v.val ∈ T)
    refine ⟨S, ?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hu).2
    · intro hv
      have hvV : v ∈ V := mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨hT, hv⟩⟩
      exact Finset.mem_image.mpr ⟨⟨v, hvV⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have heq : geometricOpenFaceUnion p F = ⋃ T ∈ G, openGeometricSimplex T := by
    rw [geometricOpenFaceUnion_eq_biUnion p hp F]
    ext y
    constructor
    · intro hy
      obtain ⟨S, hy⟩ := mem_iUnion.mp hy
      obtain ⟨hS, hy⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨S.image p, mem_iUnion.mpr ⟨hS, hy⟩⟩
    · intro hy
      obtain ⟨T, hy⟩ := mem_iUnion.mp hy
      obtain ⟨hT, hy⟩ := mem_iUnion.mp hy
      obtain ⟨S, hST⟩ := indexed_face T hT
      exact mem_iUnion.mpr ⟨S, mem_iUnion.mpr
        ⟨show S ∈ F from (show S.image p ∈ G from hST.symm ▸ hT), hST.symm ▸ hy⟩⟩
  rw [← heq]
  exact geometricOpenFaceUnion_admissible K p hp F hF

/-- The only geometric input is a homeomorphism to an actual finite union of open simplices. -/
def realizationOfFiniteGeometricTriangulation (D : KroneckerPublishedModuli.Datum)
    (K : Geometry.SimplicialComplex ℝ E) (G : Set (Finset E))
    (hG : G.Finite) (hGK : G ⊆ K.faces)
    (e : KroneckerPublishedModuli.canonical D ≃ₜ (⋃ T ∈ G, openGeometricSimplex T)) :
    KroneckerScopedRealization.Realization D where
  space := KroneckerPublishedModuli.canonical D
  presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  admissible := admissible_of_homotopyEquiv e.toHomotopyEquiv
    (finite_openGeometricSimplex_union_admissible K G hG hGK)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.finite_openGeometricSimplex_union_admissible
#print axioms KingDimcaExperiment.realizationOfFiniteGeometricTriangulation
