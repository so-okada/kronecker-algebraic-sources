import KingWalterPivotChart

/-! An earlier nonvanishing minor forces a nonzero entry above a pivot. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

def pivotWeight (I : Pivot m b) := ∑ j ∈ I.val, j.val

theorem pivot_image (I : Pivot m b) : I.val = Finset.univ.image (pivot I) := by
  apply Finset.coe_injective
  simp [pivot_range]

theorem pivotWeight_eq (I : Pivot m b) :
    pivotWeight I = ∑ k, (pivot I k).val := by
  unfold pivotWeight
  rw [pivot_image I, Finset.sum_image (pivot_injective I).injOn]

theorem matching (J : Pivot m b) {z : Columns m b} (h : hasPivot J z) :
    ∃ σ : Equiv.Perm (Fin b), ∀ i, z (pivot J i) (σ i) ≠ 0 := by
  have hd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)
  by_contra! hn
  apply hd
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := hn σ
  have hp : (∏ l, pivotMinor J z (σ l) l) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact hi
  rw [hp,mul_zero]

theorem matching_lt (I J : Pivot m b) (hne : J ≠ I) (hw : pivotWeight J ≤ pivotWeight I)
    (σ : Equiv.Perm (Fin b)) : ∃ i, pivot J i < pivot I (σ i) := by
  by_contra! hn
  apply hne
  rw [pivotWeight_eq, pivotWeight_eq, ← Equiv.sum_comp σ (fun i => (pivot I i).val)] at hw
  have he : pivot J = pivot I ∘ σ := by
    funext i
    exact le_antisymm (by
      by_contra! h
      exact (not_lt.mpr hw) (Finset.sum_lt_sum (fun j _ => Fin.le_def.mp (hn j))
        ⟨i,Finset.mem_univ _,Fin.lt_def.mp h⟩)) (hn i)
  apply Subtype.ext
  apply Finset.coe_injective
  rw [← pivot_range, ← pivot_range, he, Function.Surjective.range_comp σ.surjective]

def freePairs (I : Pivot m b) : Finset (Fin m × Fin b) :=
  Finset.univ.filter fun p => p.1 ∉ I.val ∧ p.1 < pivot I p.2

def earlier (I : Pivot m b) : Set (Columns m b) :=
  {z | ∃ p ∈ freePairs I, z p.1 p.2 ≠ 0}

theorem earlier_of_pivot (I J : Pivot m b) (hne : J ≠ I) (hw : pivotWeight J ≤ pivotWeight I)
    {z : Columns m b} (hz : z ∈ pivotSlice I) (h : hasPivot J z) : z ∈ earlier I := by
  obtain ⟨σ,hσ⟩ := matching J h
  obtain ⟨i,hi⟩ := matching_lt I J hne hw σ
  refine ⟨(pivot J i,σ i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hi⟩,hσ i⟩
  change pivot J i ∉ I.val
  intro hj
  obtain ⟨l,hl⟩ := (show pivot J i ∈ Set.range (pivot I) by rw [pivot_range]; exact hj)
  have hn : σ i ≠ l := by rintro he; rw [he,hl] at hi; exact lt_irrefl _ hi
  apply hσ i
  rw [← hl, (pivotSlice_iff I z).mp hz l, Pi.single_eq_of_ne hn]

end KingWalterExperiment
