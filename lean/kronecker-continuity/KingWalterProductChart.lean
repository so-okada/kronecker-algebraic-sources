import KingWalterGrassmannBetti
import Mathlib.Topology.Homeomorph.Lemmas

/-! Simultaneous pivot charts for any finite family of Grassmannians. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace KingWalterExperiment
open Module KroneckerAllMPublishedDatum KroneckerScopedModuli
variable {ι : Type} [Fintype ι] (G : Geometry) {m b : ι → ℕ}

abbrev PivotFamily (m b : ι → ℕ) := ∀ i, Pivot (m i) (b i)
abbrev GrassmannFamily (m b : ι → ℕ) := ∀ i, G.space (datum (m i) 1 (b i))

def familyChart (I : PivotFamily m b) : Set (GrassmannFamily G m b) :=
  {x | ∀ i, x i ∈ pivotChart G (I i)}

theorem familyChart_open (I : PivotFamily m b) : IsOpen (familyChart G I) := by
  have he : familyChart G I = ⋂ i, (fun x : GrassmannFamily G m b => x i) ⁻¹' pivotChart G (I i) := by
    ext
    simp [familyChart]
  rw [he]
  exact isOpen_iInter_of_finite fun i => (pivotChart_open G _).preimage (continuous_apply i)

omit [Fintype ι] in
theorem familyChart_cover (x : GrassmannFamily G m b) : ∃ I, x ∈ familyChart G I := by
  have h (i : ι) : ∃ J : Pivot (m i) (b i), x i ∈ pivotChart G J := by
    obtain ⟨z,hz⟩ := (columnProject_quotient G (m i) (b i)).surjective (x i)
    obtain ⟨J,hJ⟩ := full_has_pivot z
    exact ⟨J,z,hJ,hz⟩
  choose I hI using h
  exact ⟨I,hI⟩

def familyHomeo (I : PivotFamily m b) :
    (∀ i, FreeBlock (I i)) ≃ₜ familyChart G I := by
  let e (i : ι) := (freeBlockHomeo (I i)).trans (pivotHomeo G (I i))
  refine {
    toFun := fun z => ⟨fun i => (e i (z i)).val, fun i => (e i (z i)).property⟩
    invFun := fun x i => (e i).symm ⟨x.val i,x.property i⟩
    left_inv := fun z => funext fun i => (e i).symm_apply_apply (z i)
    right_inv := fun x => Subtype.ext (funext fun i => congrArg Subtype.val
      ((e i).apply_symm_apply ⟨x.val i,x.property i⟩))
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · exact (continuous_pi fun i => continuous_subtypeVal.comp
      ((e i).continuous.comp (continuous_apply i))).subtype_mk _
  · apply continuous_pi
    intro i
    exact (e i).symm.continuous.comp
      (((continuous_apply i).comp continuous_subtypeVal).subtype_mk _)

abbrev EarlierFamily (I : PivotFamily m b) := ∀ i, freePairs (I i) → ℂ

def familyCut (I : PivotFamily m b) : (∀ i, FreeBlock (I i)) →L[ℝ] EarlierFamily I :=
  ContinuousLinearMap.pi fun i => (earlierBlock (I i)).comp (ContinuousLinearMap.proj i)

omit [Fintype ι] in
theorem familyCut_surjective (I : PivotFamily m b) : Function.Surjective (familyCut I) := by
  intro y
  choose x h using fun i => earlierBlock_surjective (I i) (y i)
  exact ⟨x,funext h⟩

def familyWeight (I : PivotFamily m b) := ∑ i, pivotWeight (I i)

theorem lighter_component (I J : PivotFamily m b) (hne : J ≠ I)
    (hw : familyWeight J ≤ familyWeight I) :
    ∃ i, J i ≠ I i ∧ pivotWeight (J i) ≤ pivotWeight (I i) := by
  by_contra! hn
  obtain ⟨i,hi⟩ : ∃ i, J i ≠ I i := Function.ne_iff.mp hne
  apply (not_lt.mpr hw)
  apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ _,hn i hi⟩
  intro j _
  by_cases h : J j = I j
  · rw [h]
  · exact (hn j h).le

theorem lighter_update (I : PivotFamily m b) (i : ι) (K : Pivot (m i) (b i))
    (hk : pivotWeight K < pivotWeight (I i)) [DecidableEq ι] :
    familyWeight (Function.update I i K) < familyWeight I := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst j
      simpa using hk.le
    · rw [Function.update_of_ne h]
  · exact ⟨i,Finset.mem_univ _, by simpa using hk⟩

end KingWalterExperiment
