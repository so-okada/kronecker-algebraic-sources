import BarycentricCarrier

/-!
The barycentric map embeds the coordinate carrier of a finite vertex indexing
of a geometric simplicial complex. The proof uses the actual common-face
intersection condition and uniqueness of weights on an affinely independent
face.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology
open scoped Classical

private theorem sum_extendByZero {α M : Type*} [AddCommMonoid M]
    (S R : Finset α) (hR : R ⊆ S) (w : α → M) :
    (∑ v ∈ S, if v ∈ R then w v else 0) = ∑ v ∈ R, w v := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hR h, h⟩⟩

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two barycentric descriptions in the complex determine the same weights. -/
theorem barycentricMap_injOn (K : Geometry.SimplicialComplex ℝ E)
    (p : ι → E) (hp : Function.Injective p) :
    Set.InjOn (barycentricMap p) (polyhedralCarrier (indexedGeometricComplex K p)) := by
  intro x hx y hy hxy
  let S := (positiveSupport x).image p
  let T := (positiveSupport y).image p
  have hS : S ∈ K.faces := hx.2.2
  have hT : T ∈ K.faces := hy.2.2
  have hxmem := barycentricMap_mem_convexHull_support p hp x hx.1 hx.2.1
  have hymem := barycentricMap_mem_convexHull_support p hp y hy.1 hy.2.1
  have hinter : barycentricMap p x ∈ convexHull ℝ ((S ∩ T : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hS hT ⟨hxmem, hxy.symm ▸ hymem⟩
  obtain ⟨w, _, hw, hwp⟩ := Finset.mem_convexHull'.mp hinter
  let wR : E → ℝ := fun v => if v ∈ S ∩ T then w v else 0
  have compare (z : ι → ℝ)
      (hz : z ∈ polyhedralCarrier (indexedGeometricComplex K p))
      (hR : S ∩ T ⊆ (positiveSupport z).image p)
      (hzval : barycentricMap p z = barycentricMap p x) :
      ∀ v ∈ (positiveSupport z).image p, vertexWeights p z v = wR v := by
    apply (K.indep hz.2.2).eq_of_sum_eq_sum_subtype
    · change (∑ v ∈ (positiveSupport z).image p, vertexWeights p z v) =
        ∑ v ∈ (positiveSupport z).image p, if v ∈ S ∩ T then w v else 0
      rw [sum_vertexWeights p hp z hz.1, sum_extendByZero _ _ hR w, hz.2.1, hw]
    · change (∑ v ∈ (positiveSupport z).image p, vertexWeights p z v • v) =
        ∑ v ∈ (positiveSupport z).image p, (if v ∈ S ∩ T then w v else 0) • v
      simp only [ite_smul, zero_smul]
      rw [weightedSum_vertexWeights p hp z hz.1,
        sum_extendByZero _ _ hR (fun v => w v • v), hwp, hzval]
  have hxw := compare x hx Finset.inter_subset_left rfl
  have hyw := compare y hy Finset.inter_subset_right hxy.symm
  funext i
  by_cases hxi : i ∈ positiveSupport x
  · have hpx : p i ∈ S := Finset.mem_image.mpr ⟨i, hxi, rfl⟩
    have hix : x i = wR (p i) := by
      simpa only [vertexWeights_apply p hp] using hxw (p i) hpx
    by_cases hyi : i ∈ positiveSupport y
    · have hpy : p i ∈ T := Finset.mem_image.mpr ⟨i, hyi, rfl⟩
      have hiy : y i = wR (p i) := by
        simpa only [vertexWeights_apply p hp] using hyw (p i) hpy
      exact hix.trans hiy.symm
    · have hpy : p i ∉ T := by
        intro h
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
        exact hyi (hp heq ▸ hj)
      rw [coordinate_zero_of_not_support y hy.1 hyi, hix]
      simp [wR, hpy]
  · by_cases hyi : i ∈ positiveSupport y
    · have hpy : p i ∈ T := Finset.mem_image.mpr ⟨i, hyi, rfl⟩
      have hiy : y i = wR (p i) := by
        simpa only [vertexWeights_apply p hp] using hyw (p i) hpy
      have hpx : p i ∉ S := by
        intro h
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
        exact hxi (hp heq ▸ hj)
      rw [coordinate_zero_of_not_support x hx.1 hxi, hiy]
      simp [wR, hpx]
    · rw [coordinate_zero_of_not_support x hx.1 hxi,
        coordinate_zero_of_not_support y hy.1 hyi]

/-- Compactness supplies the topology, after the weight-uniqueness proof. -/
theorem barycentricMap_isClosedEmbedding (K : Geometry.SimplicialComplex ℝ E)
    (p : ι → E) (hp : Function.Injective p) :
    IsClosedEmbedding (fun x : polyhedralCarrier (indexedGeometricComplex K p) =>
      barycentricMap p x.val) := by
  let : CompactSpace (polyhedralCarrier (indexedGeometricComplex K p)) :=
    isCompact_iff_compactSpace.mp (isCompact_polyhedralCarrier _)
  apply ((continuous_barycentricMap p).comp continuous_subtypeVal).isClosedEmbedding
  intro x y hxy
  exact Subtype.ext (barycentricMap_injOn K p hp x.property y.property hxy)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.barycentricMap_injOn
#print axioms KingDimcaExperiment.barycentricMap_isClosedEmbedding
