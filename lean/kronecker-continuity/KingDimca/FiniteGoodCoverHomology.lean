import OpenCoverHomology
import KroneckerEmptySingularEuler
import Mathlib.Topology.Homotopy.Contractible

/-! Section 2.1. Finite open covers whose nonempty finite intersections are
contractible give finite rational homology. The induction uses the Mayer–Vietoris
sequence from DifferentialGeometry through `OpenCoverHomology`. -/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open KroneckerOrdinarySingularEuler

def subsetPreimageHomeomorph {X : Type*} [TopologicalSpace X]
    (S T : Set X) (h : T ⊆ S) : (Subtype.val ⁻¹' T : Set S) ≃ₜ T where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

def univSubtypeHomeomorph (X : Type*) [TopologicalSpace X] :
    (Set.univ : Set X) ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x, Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

theorem admissible_union (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hu : Admissible (TopCat.of U)) (hv : Admissible (TopCat.of V))
    (hi : Admissible (TopCat.of (U ∩ V : Set X))) :
    Admissible (TopCat.of (U ∪ V : Set X)) := by
  let Y := TopCat.of (U ∪ V : Set X)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  have hu' : Admissible (TopCat.of U') :=
    admissible_of_homotopyEquiv
      (subsetPreimageHomeomorph (U ∪ V) U Set.subset_union_left).toHomotopyEquiv hu
  have hv' : Admissible (TopCat.of V') :=
    admissible_of_homotopyEquiv
      (subsetPreimageHomeomorph (U ∪ V) V Set.subset_union_right).toHomotopyEquiv hv
  have hi' : Admissible (TopCat.of (U' ∩ V' : Set Y)) := by
    have heq : (U' ∩ V' : Set Y) = (Subtype.val : Y → X) ⁻¹' (U ∩ V) := by
      ext x
      rfl
    rw [heq]
    exact admissible_of_homotopyEquiv
      (subsetPreimageHomeomorph (U ∪ V) (U ∩ V)
        (Set.inter_subset_left.trans Set.subset_union_left)).toHomotopyEquiv hi
  exact admissible_of_two_open_cover Y U' V'
    (hU.preimage continuous_subtypeVal) (hV.preimage continuous_subtypeVal)
    (fun x => x.property) hu' hv' hi'

theorem admissible_biUnion_finset (X : TopCat.{0}) {ι : Type}
    (U : ι → Set X) (S : Finset ι)
    (hopen : ∀ i ∈ S, IsOpen (U i))
    (hinter : ∀ T : Finset ι, T ⊆ S → T.Nonempty →
      Admissible (TopCat.of (⋂ i ∈ T, U i))) :
    Admissible (TopCat.of (⋃ i ∈ S, U i)) := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have heq : (⋃ i ∈ (∅ : Finset ι), U i) = ∅ := by simp
    rw [heq]
    exact empty_admissible _
  | @insert i S hi ih =>
    have hUi : IsOpen (U i) := hopen i (Finset.mem_insert_self _ _)
    have hUS : IsOpen (⋃ j ∈ S, U j) :=
      isOpen_iUnion fun j => isOpen_iUnion fun hj => hopen j (Finset.mem_insert_of_mem hj)
    have hui : Admissible (TopCat.of (U i)) := by
      have h := hinter {i} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (Finset.singleton_nonempty i)
      have heq : (⋂ j ∈ ({i} : Finset ι), U j) = U i := by
        ext x
        simp
      rw [heq] at h
      exact h
    have huS : Admissible (TopCat.of (⋃ j ∈ S, U j)) :=
      ih U (fun j hj => hopen j (Finset.mem_insert_of_mem hj))
        (fun T hT hn => hinter T (hT.trans (Finset.subset_insert _ _)) hn)
    have hsub : ∀ T : Finset ι, T ⊆ S → T.Nonempty →
        Admissible (TopCat.of (⋂ j ∈ T, U i ∩ U j)) := by
      intro T hT hn
      have heq : (⋂ j ∈ T, U i ∩ U j) = ⋂ j ∈ insert i T, U j := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
        constructor
        · intro h j hj
          rcases hj with rfl | hj
          · obtain ⟨k, hk⟩ := hn
            exact (h k hk).1
          · exact (h j hj).2
        · intro h j hj
          exact ⟨h i (Or.inl rfl), h j (Or.inr hj)⟩
      rw [heq]
      exact hinter (insert i T) (Finset.insert_subset_insert i hT) (Finset.insert_nonempty _ _)
    have hI := ih (fun j => U i ∩ U j)
      (fun j hj => hUi.inter (hopen j (Finset.mem_insert_of_mem hj))) hsub
    have hiS : Admissible (TopCat.of (U i ∩ ⋃ j ∈ S, U j : Set X)) := by
      have heq : (⋃ j ∈ S, U i ∩ U j) = (U i ∩ ⋃ j ∈ S, U j : Set X) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · rintro ⟨j, hj, hxi, hxj⟩
          exact ⟨hxi, j, hj, hxj⟩
        · rintro ⟨hxi, j, hj, hxj⟩
          exact ⟨j, hj, hxi, hxj⟩
      rw [heq] at hI
      exact hI
    have heq : (⋃ j ∈ insert i S, U j) = U i ∪ ⋃ j ∈ S, U j := by simp
    rw [heq]
    exact admissible_union X (U i) (⋃ j ∈ S, U j) hUi hUS hui huS hiS

theorem admissible_of_finite_open_cover (X : TopCat.{0}) {ι : Type} [Fintype ι]
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = Set.univ)
    (hinter : ∀ T : Finset ι, T.Nonempty → Admissible (TopCat.of (⋂ i ∈ T, U i))) :
    Admissible X := by
  classical
  have h := admissible_biUnion_finset X U Finset.univ (fun i _ => hopen i)
    (fun T _ hn => hinter T hn)
  have heq : (⋃ i ∈ (Finset.univ : Finset ι), U i) = Set.univ := by simpa using hcover
  rw [heq] at h
  exact admissible_of_homotopyEquiv (univSubtypeHomeomorph X).symm.toHomotopyEquiv h

theorem contractible_admissible (X : TopCat.{0}) [ContractibleSpace X] : Admissible X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact admissible_of_homotopyEquiv (Y := TopCat.of Unit) e (singleton_admissible _)

/-- A finite good open cover suffices for actual rational singular homology.
Empty intersections and an empty index type are included. -/
theorem admissible_of_finite_good_open_cover (X : TopCat.{0}) {ι : Type} [Fintype ι]
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ T : Finset ι, T.Nonempty →
      IsEmpty (⋂ i ∈ T, U i) ∨ ContractibleSpace (⋂ i ∈ T, U i)) : Admissible X := by
  apply admissible_of_finite_open_cover X U hopen hcover
  intro T hn
  rcases hgood T hn with he | hc
  · let := he
    exact empty_admissible _
  · let := hc
    exact contractible_admissible _

/-- The exact production realization from a finite good open cover of the
canonical quotient. There is no additional homology-comparison hypothesis. -/
def realizationOfFiniteGoodOpenCover (D : KroneckerPublishedModuli.Datum)
    {ι : Type} [Fintype ι] (U : ι → Set (KroneckerPublishedModuli.canonical D))
    (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ T : Finset ι, T.Nonempty →
      IsEmpty (⋂ i ∈ T, U i) ∨ ContractibleSpace (⋂ i ∈ T, U i)) :
    KroneckerScopedRealization.Realization D where
  space := KroneckerPublishedModuli.canonical D
  presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  admissible := admissible_of_finite_good_open_cover _ U hopen hcover hgood

end KingDimcaExperiment

#print axioms KingDimcaExperiment.admissible_of_finite_good_open_cover
#print axioms KingDimcaExperiment.realizationOfFiniteGoodOpenCover
