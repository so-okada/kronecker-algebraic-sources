import OpenSimplexCoverGeometry

/-!
Finite rational singular homology of an arbitrary union of relatively open
faces on a finite vertex set. No downward-closure or compactness hypothesis is
imposed on the selected faces. A triangulated quotient may use this result
directly, without first constructing a compact finite homotopy model.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open KroneckerOrdinarySingularEuler

variable {ι : Type} [Fintype ι]

def separatedIntersectionHomeomorph (F : Set (Finset ι)) (S : Finset (Finset ι)) :
    (⋂ T ∈ S, separatedStar F T) ≃ₜ separatedIntersection F S where
  toFun x := ⟨x.val.val, x.val.property, fun T hT =>
    Set.mem_iInter.mp (Set.mem_iInter.mp x.property T) hT⟩
  invFun x := ⟨⟨x.val, x.property.1⟩,
    Set.mem_iInter.mpr (fun T => Set.mem_iInter.mpr (fun hT => x.property.2 T hT))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem separatedStars_good (F : Set (Finset ι)) (S : Finset (Finset ι))
    (hS : S.Nonempty) :
    IsEmpty (⋂ T ∈ S, separatedStar F T) ∨
      ContractibleSpace (⋂ T ∈ S, separatedStar F T) := by
  classical
  by_cases hn : (separatedIntersection F S).Nonempty
  · right
    obtain ⟨c, hc⟩ := separatedIntersection_starConvex F S hS hn
    let : ContractibleSpace (separatedIntersection F S) := hc.contractibleSpace hn
    exact (separatedIntersectionHomeomorph F S).contractibleSpace
  · left
    exact ⟨fun x => hn ⟨(separatedIntersectionHomeomorph F S x).val,
      (separatedIntersectionHomeomorph F S x).property⟩⟩

/-- A union of open coordinate faces has actual finite rational singular homology,
including the noncompact and empty cases. -/
theorem openFaceUnion_admissible (F : Set (Finset ι)) :
    Admissible (TopCat.of (openFaceUnion F)) := by
  classical
  exact admissible_of_finite_good_open_cover _ (separatedStar F)
    (isOpen_separatedStar F) (separatedStars_cover F) (separatedStars_good F)

/-- The geometric input is a homeomorphism to a finite union of open simplices.
No compactness, homotopy-model construction, or homology comparison is assumed. -/
def realizationOfOpenFaceTriangulation (D : KroneckerPublishedModuli.Datum)
    (F : Set (Finset ι))
    (e : KroneckerPublishedModuli.canonical D ≃ₜ openFaceUnion F) :
    KroneckerScopedRealization.Realization D where
  space := KroneckerPublishedModuli.canonical D
  presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  admissible := admissible_of_homotopyEquiv e.toHomotopyEquiv (openFaceUnion_admissible F)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.separatedStars_good
#print axioms KingDimcaExperiment.openFaceUnion_admissible
#print axioms KingDimcaExperiment.realizationOfOpenFaceTriangulation
