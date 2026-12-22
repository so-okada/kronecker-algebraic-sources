import BarycentricEmbedding
import GeometricOpenSimplex

/-!
Transfer the finite singular-homology theorem from coordinate open faces to
their geometric barycentric images. The selected faces need not be closed
under taking subfaces.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology KroneckerOrdinarySingularEuler
open scoped Classical

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points given by normalized positive barycentric coordinates on a selected face. -/
def geometricOpenFaceUnion (p : ι → E) (F : Set (Finset ι)) : Set E :=
  barycentricMap p '' openFaceUnion F

/-- The image consists exactly of the usual strictly positive combinations. -/
theorem geometricOpenFaceUnion_eq_biUnion (p : ι → E) (hp : Function.Injective p)
    (F : Set (Finset ι)) :
    geometricOpenFaceUnion p F = ⋃ T ∈ F, openGeometricSimplex (T.image p) := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨positiveSupport x, mem_iUnion.mpr ⟨hx.2.2,
      barycentricMap_mem_openGeometricSimplex p hp x hx.1 hx.2.1⟩⟩
  · intro hy
    obtain ⟨T, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hT, hy⟩ := mem_iUnion.mp hy
    obtain ⟨x, hn, hs, hsupport, hxy⟩ := openGeometricSimplex_mem_image p hp T hy
    exact ⟨x, ⟨hn, hs, hsupport.symm ▸ hT⟩, hxy⟩

theorem openFaceUnion_subset_polyhedralCarrier (K : PreAbstractSimplicialComplex ι)
    (F : Set (Finset ι)) (hF : F ⊆ K.faces) : openFaceUnion F ⊆ polyhedralCarrier K :=
  fun _ hx => ⟨hx.1, hx.2.1, hF hx.2.2⟩

/-- The barycentric homeomorphism restricts to any selected set of open faces. -/
def geometricOpenFaceHomeomorph (K : Geometry.SimplicialComplex ℝ E)
    (p : ι → E) (hp : Function.Injective p)
    (F : Set (Finset ι)) (hF : F ⊆ (indexedGeometricComplex K p).faces) :
    openFaceUnion F ≃ₜ geometricOpenFaceUnion p F := by
  let P := polyhedralCarrier (indexedGeometricComplex K p)
  let S : Set P := Subtype.val ⁻¹' openFaceUnion F
  let f : P → E := fun x => barycentricMap p x.val
  have hEmb : IsEmbedding f := (barycentricMap_isClosedEmbedding K p hp).isEmbedding
  have heq : f '' S = geometricOpenFaceUnion p F := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, openFaceUnion_subset_polyhedralCarrier _ F hF hx⟩, hx, rfl⟩
  exact (subsetPreimageHomeomorph P (openFaceUnion F)
    (openFaceUnion_subset_polyhedralCarrier _ F hF)).symm.trans
    ((hEmb.homeomorphImage S).trans (Homeomorph.setCongr heq))

/-- Actual rational singular homology of a possibly noncompact geometric union. -/
theorem geometricOpenFaceUnion_admissible (K : Geometry.SimplicialComplex ℝ E)
    (p : ι → E) (hp : Function.Injective p)
    (F : Set (Finset ι)) (hF : F ⊆ (indexedGeometricComplex K p).faces) :
    Admissible (TopCat.of (geometricOpenFaceUnion p F)) :=
  admissible_of_homotopyEquiv
    (geometricOpenFaceHomeomorph K p hp F hF).symm.toHomotopyEquiv
    (openFaceUnion_admissible F)

/-- A geometric triangulation supplies the exact realization type in production. -/
def realizationOfGeometricOpenFaceTriangulation (D : KroneckerPublishedModuli.Datum)
    (K : Geometry.SimplicialComplex ℝ E) (p : ι → E) (hp : Function.Injective p)
    (F : Set (Finset ι)) (hF : F ⊆ (indexedGeometricComplex K p).faces)
    (e : KroneckerPublishedModuli.canonical D ≃ₜ geometricOpenFaceUnion p F) :
    KroneckerScopedRealization.Realization D where
  space := KroneckerPublishedModuli.canonical D
  presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  admissible := admissible_of_homotopyEquiv e.toHomotopyEquiv
    (geometricOpenFaceUnion_admissible K p hp F hF)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.geometricOpenFaceUnion_eq_biUnion
#print axioms KingDimcaExperiment.geometricOpenFaceHomeomorph
#print axioms KingDimcaExperiment.geometricOpenFaceUnion_admissible
#print axioms KingDimcaExperiment.realizationOfGeometricOpenFaceTriangulation
