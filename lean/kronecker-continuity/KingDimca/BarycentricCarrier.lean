import OpenSimplexHomology
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Compactness of the coordinate carrier and the affine barycentric map to a
geometric simplicial complex. Vertex maps are explicit, and the existing
geometric complex controls face independence and intersections.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology
open scoped Classical

variable {ι : Type} [Fintype ι]

def closedCoordinateFace (T : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i ∉ T, x i = 0}

theorem isClosed_closedCoordinateFace (T : Finset ι) : IsClosed (closedCoordinateFace T) := by
  have heq : closedCoordinateFace T =
      (⋂ i, {x : ι → ℝ | 0 ≤ x i}) ∩ {x : ι → ℝ | (∑ i, x i) = 1} ∩
      (⋂ i, ⋂ (_ : i ∉ T), {x : ι → ℝ | x i = 0}) := by
    ext x
    simp [closedCoordinateFace, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq ?_ continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)
  fun_prop

theorem polyhedralCarrier_eq_iUnion_faces (K : PreAbstractSimplicialComplex ι) :
    polyhedralCarrier K = ⋃ T : K.faces, closedCoordinateFace T.val := by
  classical
  ext x
  constructor
  · intro hx
    refine mem_iUnion.mpr ⟨⟨positiveSupport x, hx.2.2⟩, hx.1, hx.2.1, ?_⟩
    intro i hi
    exact le_antisymm (le_of_not_gt fun hp => hi ((mem_positiveSupport x i).mpr hp)) (hx.1 i)
  · intro hx
    obtain ⟨T, hn, hs, hz⟩ := mem_iUnion.mp hx
    refine ⟨hn, hs, (K.isRelLowerSet_faces T.property).2 ?_
      (positiveSupport_nonempty_of_sum_eq_one x hs)⟩
    intro i hi
    by_contra h
    have hp := (mem_positiveSupport x i).mp hi
    rw [hz i h] at hp
    exact (lt_irrefl 0) hp

theorem isClosed_polyhedralCarrier (K : PreAbstractSimplicialComplex ι) :
    IsClosed (polyhedralCarrier K) := by
  classical
  rw [polyhedralCarrier_eq_iUnion_faces]
  exact isClosed_iUnion_of_finite fun T => isClosed_closedCoordinateFace T.val

theorem isCompact_polyhedralCarrier (K : PreAbstractSimplicialComplex ι) :
    IsCompact (polyhedralCarrier K) := by
  apply (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
    (isClosed_polyhedralCarrier K)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hx.1 j)
    (Finset.mem_univ i)
  exact h.trans_eq hx.2.1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def barycentricMap (p : ι → E) (x : ι → ℝ) : E := ∑ i, x i • p i

theorem continuous_barycentricMap (p : ι → E) : Continuous (barycentricMap p) := by
  unfold barycentricMap
  fun_prop

def indexedGeometricComplex (K : Geometry.SimplicialComplex ℝ E) (p : ι → E) :
    PreAbstractSimplicialComplex ι := by
  classical
  exact {
    faces := {S | S.image p ∈ K.faces}
    isRelLowerSet_faces := fun {S} hS =>
      ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces hS).1,
        fun T hTS hT => K.down_closed hS (Finset.image_subset_image hTS) (hT.image p)⟩
  }

/-- Extend the coordinate weights by zero outside the chosen vertex image. -/
def vertexWeights (p : ι → E) (x : ι → ℝ) : E → ℝ := Function.extend p x 0

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem vertexWeights_apply (p : ι → E) (hp : Function.Injective p)
    (x : ι → ℝ) (i : ι) : vertexWeights p x (p i) = x i :=
  hp.extend_apply x 0 i

theorem coordinate_zero_of_not_support (x : ι → ℝ) (hn : ∀ i, 0 ≤ x i)
    {i : ι} (hi : i ∉ positiveSupport x) : x i = 0 :=
  le_antisymm (le_of_not_gt fun h => hi ((mem_positiveSupport x i).mpr h)) (hn i)

theorem sum_positiveSupport (x : ι → ℝ) (hn : ∀ i, 0 ≤ x i) :
    (∑ i ∈ positiveSupport x, x i) = ∑ i, x i := by
  classical
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    coordinate_zero_of_not_support x hn hi

theorem weightedSum_positiveSupport (p : ι → E) (x : ι → ℝ) (hn : ∀ i, 0 ≤ x i) :
    (∑ i ∈ positiveSupport x, x i • p i) = barycentricMap p x := by
  classical
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [coordinate_zero_of_not_support x hn hi, zero_smul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_vertexWeights (p : ι → E) (hp : Function.Injective p)
    (x : ι → ℝ) (hn : ∀ i, 0 ≤ x i) :
    (∑ v ∈ (positiveSupport x).image p, vertexWeights p x v) = ∑ i, x i := by
  classical
  rw [Finset.sum_image (fun i _ j _ h => hp h)]
  simp only [vertexWeights_apply p hp]
  exact sum_positiveSupport x hn

theorem weightedSum_vertexWeights (p : ι → E) (hp : Function.Injective p)
    (x : ι → ℝ) (hn : ∀ i, 0 ≤ x i) :
    (∑ v ∈ (positiveSupport x).image p, vertexWeights p x v • v) = barycentricMap p x := by
  classical
  rw [Finset.sum_image (fun i _ j _ h => hp h)]
  simp only [vertexWeights_apply p hp]
  exact weightedSum_positiveSupport p x hn

theorem barycentricMap_mem_convexHull_support (p : ι → E) (hp : Function.Injective p)
    (x : ι → ℝ) (hn : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) :
    barycentricMap p x ∈ convexHull ℝ ((positiveSupport x).image p : Set E) := by
  classical
  apply Finset.mem_convexHull'.mpr
  refine ⟨vertexWeights p x, ?_, (sum_vertexWeights p hp x hn).trans hs,
    weightedSum_vertexWeights p hp x hn⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  simpa only [vertexWeights_apply p hp] using hn i

end KingDimcaExperiment

#print axioms KingDimcaExperiment.isCompact_polyhedralCarrier
#print axioms KingDimcaExperiment.barycentricMap_mem_convexHull_support
