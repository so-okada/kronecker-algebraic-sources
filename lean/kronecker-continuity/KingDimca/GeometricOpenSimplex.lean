import BarycentricCarrier

/-!
Relatively open geometric simplices are described by strictly positive
barycentric weights. This file identifies that description with the coordinate
open-face model, for an injective finite indexing of the vertices.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set
open scoped Classical

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def openGeometricSimplex (S : Finset E) : Set E :=
  {y | ∃ w : E → ℝ, (∀ v ∈ S, 0 < w v) ∧
    (∑ v ∈ S, w v) = 1 ∧ (∑ v ∈ S, w v • v) = y}

def indexedSimplexWeights (p : ι → E) (T : Finset ι) (w : E → ℝ) : ι → ℝ :=
  fun i => if i ∈ T then w (p i) else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_indexedSimplexWeights (p : ι → E) (hp : Function.Injective p)
    (T : Finset ι) (w : E → ℝ) :
    (∑ i, indexedSimplexWeights p T w i) = ∑ v ∈ T.image p, w v := by
  simp only [indexedSimplexWeights, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  symm
  exact Finset.sum_image (fun i _ j _ h => hp h)

theorem barycentricMap_indexedSimplexWeights (p : ι → E) (hp : Function.Injective p)
    (T : Finset ι) (w : E → ℝ) :
    barycentricMap p (indexedSimplexWeights p T w) = ∑ v ∈ T.image p, w v • v := by
  simp only [barycentricMap, indexedSimplexWeights, ite_smul, zero_smul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  symm
  exact Finset.sum_image (fun i _ j _ h => hp h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem positiveSupport_indexedSimplexWeights (p : ι → E)
    (T : Finset ι) (w : E → ℝ) (hw : ∀ v ∈ T.image p, 0 < w v) :
    positiveSupport (indexedSimplexWeights p T w) = T := by
  ext i
  rw [mem_positiveSupport]
  by_cases hi : i ∈ T
  · simp [indexedSimplexWeights, hi, hw (p i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
  · simp [indexedSimplexWeights, hi]

/-- A coordinate point with support T gives a positive combination of the vertices p(T). -/
theorem barycentricMap_mem_openGeometricSimplex (p : ι → E) (hp : Function.Injective p)
    (x : ι → ℝ) (hn : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) :
    barycentricMap p x ∈ openGeometricSimplex ((positiveSupport x).image p) := by
  refine ⟨vertexWeights p x, ?_, (sum_vertexWeights p hp x hn).trans hs,
    weightedSum_vertexWeights p hp x hn⟩
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  simpa only [vertexWeights_apply p hp] using (mem_positiveSupport x i).mp hi

/-- Positive weights on p(T) pull back to exactly the coordinate open face T. -/
theorem openGeometricSimplex_mem_image (p : ι → E) (hp : Function.Injective p)
    (T : Finset ι) {y : E} (hy : y ∈ openGeometricSimplex (T.image p)) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      positiveSupport x = T ∧ barycentricMap p x = y := by
  obtain ⟨w, hw, hs, hyw⟩ := hy
  refine ⟨indexedSimplexWeights p T w, ?_,
    (sum_indexedSimplexWeights p hp T w).trans hs,
    positiveSupport_indexedSimplexWeights p T w hw,
    (barycentricMap_indexedSimplexWeights p hp T w).trans hyw⟩
  intro i
  by_cases hi : i ∈ T
  · simpa [indexedSimplexWeights, hi] using
      (hw (p i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)).le
  · simp [indexedSimplexWeights, hi]

end KingDimcaExperiment

#print axioms KingDimcaExperiment.barycentricMap_mem_openGeometricSimplex
#print axioms KingDimcaExperiment.openGeometricSimplex_mem_image
