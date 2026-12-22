import KingWalterPivotCuts
import KingWalterBallRanks

/-! Free entries identify each chart overlap with the complement of a linear subspace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

abbrev FreeEntry (I : Pivot m b) := {p : Fin m × Fin b // p.1 ∉ I.val}
abbrev FreeBlock (I : Pivot m b) := FreeEntry I → ℂ

def fillBlock (I : Pivot m b) (x : FreeBlock I) : Columns m b :=
  fun j k => if h : j ∈ I.val then fillSlice I 0 j k else x ⟨(j,k),h⟩

theorem fillBlock_mem (I : Pivot m b) (x : FreeBlock I) : fillBlock I x ∈ pivotSlice I := by
  apply (pivotSlice_iff I _).mpr
  intro k
  funext l
  rw [fillBlock,dite_eq_left (pivot_mem I k),(pivotSlice_iff I _).mp (fillSlice_mem I 0)]

def freeBlockHomeo (I : Pivot m b) : FreeBlock I ≃ₜ pivotSlice I where
  toFun x := ⟨_,fillBlock_mem I x⟩
  invFun z p := z.val p.val.1 p.val.2
  left_inv x := by
    funext p
    exact dite_eq_right p.property
  right_inv z := by
    apply Subtype.ext
    funext j k
    by_cases h : j ∈ I.val
    · obtain ⟨l,rfl⟩ := (show j ∈ Set.range (pivot I) by rw [pivot_range]; exact h)
      change fillBlock I (fun p => z.val p.val.1 p.val.2) (pivot I l) k = z.val (pivot I l) k
      rw [fillBlock,dite_eq_left h,(pivotSlice_iff I _).mp (fillSlice_mem I 0),
        (pivotSlice_iff I _).mp z.property]
    · exact dite_eq_right h
  continuous_toFun := by
    have hc : Continuous (fillBlock I) := by
      apply continuous_pi
      intro j
      apply continuous_pi
      intro k
      by_cases h : j ∈ I.val
      · simp only [fillBlock,dite_eq_left h]
        exact continuous_const
      · simp only [fillBlock,dite_eq_right h]
        exact continuous_apply _
    exact hc.subtype_mk _
  continuous_invFun := continuous_pi fun p =>
    (continuous_apply p.val.2).comp ((continuous_apply p.val.1).comp continuous_subtypeVal)

def earlierEntry (I : Pivot m b) (p : freePairs I) : FreeEntry I :=
  ⟨p.val,(Finset.mem_filter.mp p.property).2.1⟩

def earlierBlock (I : Pivot m b) : FreeBlock I →L[ℝ] (freePairs I → ℂ) :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (earlierEntry I p)

theorem earlierBlock_surjective (I : Pivot m b) : Function.Surjective (earlierBlock I) := by
  intro y
  refine ⟨fun p => if h : p.val ∈ freePairs I then y ⟨p.val,h⟩ else 0, ?_⟩
  funext p
  change (if h : p.val ∈ freePairs I then y ⟨p.val,h⟩ else 0) = y p
  rw [dite_eq_left p.property]

theorem earlierBlock_ne (I : Pivot m b) (x : FreeBlock I) :
    earlierBlock I x ≠ 0 ↔ (freeBlockHomeo I x).val ∈ earlier I := by
  have he (p : freePairs I) :
      (freeBlockHomeo I x).val p.val.1 p.val.2 = earlierBlock I x p := by
    change fillBlock I x p.val.1 p.val.2 = _
    rw [fillBlock,dite_eq_right (show p.val.1 ∉ I.val from (earlierEntry I p).property)]
    rfl
  constructor
  · intro hn
    by_contra h
    apply hn
    funext p
    rw [← he]
    exact Classical.byContradiction fun hp => h ⟨p.val,p.property,hp⟩
  · rintro ⟨p,hp,h⟩ hz
    apply h
    exact (he ⟨p,hp⟩).trans (congrFun hz _)

theorem pivotOverlap_ranks (I : Pivot m b) :
    PunctureRanks (pivotSlice I ∩ earlier I : Set (Columns m b)) (2*(freePairs I).card) := by
  let e := (KingDimcaExperiment.univSubtypeHomeomorph (FreeBlock I)).trans (freeBlockHomeo I)
  have hc (x : (Set.univ : Set (FreeBlock I))) :
      x.val ∈ {z | earlierBlock I z ≠ 0} ↔ (e x).val ∈ earlier I :=
    earlierBlock_ne I x.val
  have H := normal_fiber_ranks (earlierBlock I) (earlierBlock_surjective I)
    Set.univ (convex_univ) isOpen_univ (Set.mem_univ _)
  rw [finrank_real_of_complex, finrank_pi, Fintype.card_coe] at H
  exact punctureRanks_homeo (restrictIntersection e hc).symm H

end KingWalterExperiment
