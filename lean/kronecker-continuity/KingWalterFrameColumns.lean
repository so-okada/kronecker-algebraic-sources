import KingWalterFiniteFrames

/-! Assemble the finite generating blocks in the stable (1,b) presentation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum
open scoped Topology Matrix
variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

variable {α : D.V → ℤ} (hα : degree D α = 1) {n : ℕ}
  (c : Fin n → Y) (f : Fin n → C(Y,ℝ)) (hf : SupportsFrames D hz P c f)

def frameColumns (v : D.V) (i x : Y) : Columns (n * D.dimension v) (D.dimension v) :=
  fun l => (frameBlock D hz P hα c f v i (finProdFinEquiv.symm l).1 x).col
    (finProdFinEquiv.symm l).2

include hf in
theorem frameColumns_full (v : D.V) (i x : Y) :
    Submodule.span ℂ (Set.range (frameColumns D hz P hα c f v i x)) = ⊤ := by
  obtain ⟨j,hj⟩ := frameBlock_full D hz P hα c f hf v i x
  let B := frameBlock D hz P hα c f v i j x
  have he : Submodule.span ℂ (Set.range B.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.mpr hj
  apply top_unique
  rw [← he]
  apply Submodule.span_mono
  rintro _ ⟨k,rfl⟩
  refine ⟨finProdFinEquiv (j,k),?_⟩
  rw [frameColumns, Equiv.symm_apply_apply]

def localFrame (v : D.V) (i x : Y) : FullColumns (n * D.dimension v) (D.dimension v) :=
  ⟨_,frameColumns_full D hz P hα c f hf v i x⟩

theorem localFrame_continuous (v : D.V) (i : Y) :
    ContinuousOn (localFrame D hz P hα c f hf v i) (sectionDomain D hz P i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.subtype_mk
  apply continuous_pi
  intro l
  apply continuous_pi
  intro k
  have h := frameBlock_continuous D hz P hα c f hf v i (finProdFinEquiv.symm l).1
  rw [continuousOn_iff_continuous_domRestrict] at h
  exact h.matrix_elem k (finProdFinEquiv.symm l).2

theorem localFrame_change (v : D.V) (i k x : Y)
    (hi : x ∈ sectionDomain D hz P i) (hk : x ∈ sectionDomain D hz P k)
    (l : Fin (n * D.dimension v)) :
    (transition D hz P hα i k x v).val *ᵥ (localFrame D hz P hα c f hf v i x).val l =
      (localFrame D hz P hα c f hf v k x).val l := by
  funext a
  exact congrArg (fun M : SquareMatrix (D.dimension v) => M a (finProdFinEquiv.symm l).2)
    (frameBlock_change D hz P hα c f hf v i k (finProdFinEquiv.symm l).1 x hi hk)

def classifyingPoint (G : Geometry) (v : D.V) (x : Y) :
    G.space (datum (n * D.dimension v) 1 (D.dimension v)) :=
  columnProject G _ _ (localFrame D hz P hα c f hf v x x)

theorem classifyingPoint_eq (G : Geometry) (v : D.V) (i x : Y)
    (hi : x ∈ sectionDomain D hz P i) :
    classifyingPoint D hz P hα c f hf G v x =
      columnProject G _ _ (localFrame D hz P hα c f hf v i x) := by
  apply (columnProject_fibers G _ _).mpr
  exact ⟨transition D hz P hα x i x v,localFrame_change D hz P hα c f hf v x i x
    (sectionDomain_spec D hz P x).2.1 hi⟩

theorem classifyingPoint_continuous (G : Geometry) (v : D.V) :
    Continuous (classifyingPoint D hz P hα c f hf G v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨ho,hx,_⟩ := sectionDomain_spec D hz P x
  have h := (columnProject_quotient G _ _).continuous.comp_continuousOn
    (localFrame_continuous D hz P hα c f hf v x)
  apply (h.continuousAt (ho.mem_nhds hx)).congr
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (classifyingPoint_eq D hz P hα c f hf G v x y hy).symm

end KingWalterExperiment
