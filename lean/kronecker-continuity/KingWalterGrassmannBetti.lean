import KingWalterGrassmannEuler
import KingWalterPivotRanks
import KingWalterCellRanks

/-! Singular Betti numbers of the moduli of dimension (1,b). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

open KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem evenRanks_union {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) [ContractibleSpace U]
    (r : ℕ → ℕ) (hv : EvenRanks V r)
    (k : ℕ) (hi : PunctureRanks (U ∩ V : Set X) (2*k)) :
    EvenRanks (U ∪ V : Set X) (fun n => (if n = 2*k then 1 else 0) + r n) := by
  let Y := TopCat.of (U ∪ V : Set X)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  let : ContractibleSpace U' :=
    (subsetPreimageHomeomorph (U ∪ V) U Set.subset_union_left).contractibleSpace_iff.mpr
      inferInstance
  have hv' : EvenRanks V' r :=
    evenRanks_homeo (subsetPreimageHomeomorph (U ∪ V) V Set.subset_union_right) hv
  have hi' : PunctureRanks (U' ∩ V' : Set Y) (2*k) :=
    punctureRanks_homeo (subsetPreimageHomeomorph (U ∪ V) (U ∩ V)
      (Set.inter_subset_left.trans Set.subset_union_left)) hi
  exact attach_ranks Y U' V' (hU.preimage continuous_subtypeVal)
    (hV.preimage continuous_subtypeVal) (fun x => x.property) r hv' k hi'

def pivotCount (s : Finset (Pivot m b)) (n : ℕ) : ℕ :=
  ∑ I ∈ s, if n = 2*(freePairs I).card then 1 else 0

theorem pivotUnion_ranks (G : Geometry) (s : Finset (Pivot m b)) (hs : initialPivots s) :
    EvenRanks (pivotUnion G s) (pivotCount s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      rw [show pivotUnion G (∅ : Finset (Pivot m b)) = ∅ by ext; simp [pivotUnion]]
      refine ⟨empty_admissible _,fun n => ?_,fun n _ => ?_⟩
      · rw [betti_empty]
        simp [pivotCount]
      · simp [pivotCount]
    obtain ⟨I,hi,hm⟩ := Finset.exists_max_image s pivotWeight h
    have hs' := ih (s.erase I) (Finset.erase_ssubset hi) (initial_erase s hs I hm)
    have h0 := punctureRanks_homeo (restrictIntersection (pivotHomeo G I)
      (earlier_iff G s hs I hi hm)).symm (pivotOverlap_ranks I)
    let : ContractibleSpace (pivotChart G I) :=
      (pivotHomeo G I).contractibleSpace_iff.mp
        ((pivotSlice_convex I).contractibleSpace ⟨_,fillSlice_mem I 0⟩)
    have he : pivotUnion G s = pivotChart G I ∪ pivotUnion G (s.erase I) := by
      conv => lhs; rw [← Finset.insert_erase hi]
      ext x
      simp only [pivotUnion, Set.mem_ofPred_eq, Finset.exists_mem_insert, Set.mem_union]
    have hr : pivotCount s = fun n =>
        (if n = 2*(freePairs I).card then 1 else 0) + pivotCount (s.erase I) n := by
      funext n
      unfold pivotCount
      exact (Finset.add_sum_erase s _ hi).symm
    rw [he,hr]
    exact evenRanks_union _ _ (pivotChart_open G I) (pivotUnion_open G (s.erase I))
      _ hs' _ h0

theorem grassmann_ranks (G : Geometry) (m b : ℕ) :
    EvenRanks (G.space (datum m 1 b)) (pivotCount (Finset.univ : Finset (Pivot m b))) := by
  have hu : pivotUnion G (Finset.univ : Finset (Pivot m b)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z,rfl⟩ := (columnProject_quotient G m b).surjective x
    obtain ⟨I,hI⟩ := full_has_pivot z
    exact ⟨I,Finset.mem_univ _,(mem_pivotChart G I z).mpr hI⟩
  have he := pivotUnion_ranks G (Finset.univ : Finset (Pivot m b))
    (fun _ _ J _ => Finset.mem_univ J)
  rw [hu] at he
  exact evenRanks_homeo (KingDimcaExperiment.univSubtypeHomeomorph _).symm he

theorem grassmann_odd_vanishing (G : Geometry) (m b n : ℕ) (hn : Odd n) :
    betti (G.space (datum m 1 b)) n = 0 :=
  ((grassmann_ranks G m b).2.1 n).trans ((grassmann_ranks G m b).2.2 n hn)

end KingWalterExperiment
