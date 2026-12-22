import KingWalterPivotWeight

/-! A free nonzero entry supplies a minor of strictly smaller weight by a single exchange. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

theorem span_except (W : Submodule ℂ (Space b)) (k : Fin b)
    (h : ∀ i, i ≠ k → Pi.single i (1 : ℂ) ∈ W) (u : Space b) (hu : u k = 0) :
    u ∈ W := by
  have e : u = ∑ i, u i • Pi.single i (1 : ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i = k
  · rw [hi,hu,zero_smul]
    exact W.zero_mem
  · exact W.smul_mem _ (h i hi)

theorem span_replace (W : Submodule ℂ (Space b)) (k : Fin b)
    (h : ∀ i, i ≠ k → Pi.single i (1 : ℂ) ∈ W) (v : Space b) (hv : v ∈ W)
    (hne : v k ≠ 0) : W = ⊤ := by
  apply top_unique
  intro u _
  have hz : (u - (u k / v k) • v) k = 0 := by
    change u k - (u k / v k) * v k = 0
    rw [div_mul_cancel₀ _ hne, sub_self]
  exact (sub_add_cancel u ((u k / v k) • v)) ▸
    W.add_mem (span_except W k h _ hz) (W.smul_mem _ hv)

theorem pivot_of_earlier (I : Pivot m b) {z : Columns m b} (hz : z ∈ pivotSlice I)
    (h : z ∈ earlier I) : ∃ J : Pivot m b, pivotWeight J < pivotWeight I ∧ hasPivot J z := by
  obtain ⟨⟨j,k⟩,hj,hzj⟩ := h
  have hh : j ∉ I.val ∧ j < pivot I k := (Finset.mem_filter.mp hj).2
  have he (l : Fin b) : j ≠ pivot I l := by
    intro e
    exact hh.1 (e.symm ▸ pivot_mem I l)
  let p : Fin b → Fin m := fun i => if i = k then j else pivot I i
  have hp : Function.Injective p := by
    intro i l e
    by_cases hi : i = k <;> by_cases hl : l = k
    · exact hi.trans hl.symm
    · exact (he l (by simpa [p,hi,hl] using e)).elim
    · exact (he i (by simpa [p,hi,hl] using e.symm)).elim
    · exact pivot_injective I (by simpa [p,hi,hl] using e)
  have hs : Submodule.span ℂ (Set.range (z ∘ p)) = ⊤ := by
    apply span_replace _ k _ (z j) _ hzj
    · intro i hi
      apply Submodule.subset_span
      exact ⟨i,by simp [p,hi,(pivotSlice_iff I z).mp hz]⟩
    · exact Submodule.subset_span ⟨k,by simp [p]⟩
  obtain ⟨J,hJ,hpJ⟩ := pivot_from_list z p hp hs
  refine ⟨J,?_,hpJ⟩
  rw [pivotWeight_eq I]
  unfold pivotWeight
  rw [hJ,Finset.sum_image hp.injOn]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : i = k
    · subst i
      simpa [p] using (Fin.le_def.mp hh.2.le)
    · simp [p,hi]
  · exact ⟨k,Finset.mem_univ _,by simpa [p] using (Fin.lt_def.mp hh.2)⟩

end KingWalterExperiment
