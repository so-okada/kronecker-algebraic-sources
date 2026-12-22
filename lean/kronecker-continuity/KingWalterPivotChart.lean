import KingWalterPivots
import Mathlib.Analysis.Normed.Ring.Units

/-! Normalization at an invertible minor gives coordinates on the actual orbit space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

def pivotSlice (I : Pivot m b) : Set (Columns m b) := {z | pivotMinor I z = 1}

theorem pivotSlice_iff (I : Pivot m b) (z : Columns m b) :
    z ∈ pivotSlice I ↔ ∀ k, z (pivot I k) = Pi.single k 1 := by
  constructor
  · intro h k
    funext j
    have he := congrArg (fun M : SquareMatrix b => M j k) (show pivotMinor I z = 1 from h)
    simpa [pivotMinor, Matrix.one_apply, Pi.single_apply, eq_comm] using he
  · intro h
    change pivotMinor I z = 1
    ext i j
    simp [pivotMinor, h, Matrix.one_apply, Pi.single_apply]

def pivotChart (G : Geometry) (I : Pivot m b) : Set (G.space (datum m 1 b)) :=
  columnProject G m b '' {z | hasPivot I z.val}

theorem mem_pivotChart (G : Geometry) (I : Pivot m b) (z : FullColumns m b) :
    columnProject G m b z ∈ pivotChart G I ↔ hasPivot I z.val := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact pivot_invariant G I w z he hw
  · exact fun h => ⟨z,h,rfl⟩

theorem pivotChart_open (G : Geometry) (I : Pivot m b) : IsOpen (pivotChart G I) :=
  columnProject_open G m b _ ((hasPivot_open I).preimage continuous_subtypeVal)

def sliceFull (I : Pivot m b) (z : pivotSlice I) : FullColumns m b :=
  ⟨z.val,pivot_full I (by unfold hasPivot; rw [show pivotMinor I z.val = 1 from z.property]; exact isUnit_one)⟩

def sliceMap (G : Geometry) (I : Pivot m b) (z : pivotSlice I) : pivotChart G I :=
  ⟨columnProject G m b (sliceFull I z), (mem_pivotChart G I _).mpr (by
    change IsUnit (pivotMinor I z.val)
    rw [show pivotMinor I z.val = 1 from z.property]
    exact isUnit_one)⟩

theorem sliceMap_injective (G : Geometry) (I : Pivot m b) :
    Function.Injective (sliceMap G I) := by
  intro z w h
  obtain ⟨A,hA⟩ := (columnProject_fibers G (sliceFull I z) (sliceFull I w)).mp
    (congrArg Subtype.val h)
  have he := pivotMinor_change I z.val w.val A.val hA
  rw [show pivotMinor I z.val = 1 from z.property,
      show pivotMinor I w.val = 1 from w.property, mul_one] at he
  apply Subtype.ext
  funext i
  change ∀ i, A.val *ᵥ z.val i = w.val i at hA
  rw [← hA i, ← he, Matrix.one_mulVec]

def pivotNormalize (I : Pivot m b) (z : FullColumns m b) (h : hasPivot I z.val) :
    pivotSlice I :=
  ⟨fun i => (pivotMinor I z.val)⁻¹ *ᵥ z.val i, by
    change pivotMinor I _ = 1
    rw [pivotMinor_change I z.val _ (pivotMinor I z.val)⁻¹ (fun _ => rfl)]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)⟩

theorem pivotNormalize_eq (G : Geometry) (I : Pivot m b) (z : FullColumns m b)
    (h : hasPivot I z.val) :
    (sliceMap G I (pivotNormalize I z h)).val = columnProject G m b z := by
  apply (columnProject_fibers G (sliceFull I _) z).mpr
  refine ⟨(show IsUnit (pivotMinor I z.val) from h).unit, fun i => ?_⟩
  change pivotMinor I z.val *ᵥ (pivotMinor I z.val)⁻¹ *ᵥ z.val i = z.val i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.one_mulVec]

theorem sliceMap_surjective (G : Geometry) (I : Pivot m b) :
    Function.Surjective (sliceMap G I) := by
  rintro ⟨_,z,h,rfl⟩
  exact ⟨pivotNormalize I z h,Subtype.ext (pivotNormalize_eq G I z h)⟩

def pivotHomeo (G : Geometry) (I : Pivot m b) : pivotSlice I ≃ₜ pivotChart G I where
  toEquiv := Equiv.ofBijective (sliceMap G I) ⟨sliceMap_injective G I,sliceMap_surjective G I⟩
  continuous_toFun := ((columnProject_quotient G m b).continuous.comp
    (show Continuous (sliceFull I) from continuous_subtypeVal.subtype_mk _)).subtype_mk _
  continuous_invFun := by
    let e := Equiv.ofBijective (sliceMap G I) ⟨sliceMap_injective G I,sliceMap_surjective G I⟩
    let T := columnProject G m b ⁻¹' pivotChart G I
    have h (z : T) : hasPivot I z.val.val := (mem_pivotChart G I _).mp z.property
    have hz : Continuous (fun z : T => z.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hi : Continuous (fun z : T => (pivotMinor I z.val.val)⁻¹) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hd := (Matrix.isUnit_iff_isUnit_det _).mp (h z)
      exact (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hd.unit)).comp
        (f := fun x : T => pivotMinor I x.val.val) (x := z)
        ((pivotMinor_continuous I).comp hz).continuousAt
    have hc : Continuous (fun z : T => pivotNormalize I z.val (h z)) :=
      (continuous_pi fun i => hi.matrix_mulVec ((continuous_apply i).comp hz)).subtype_mk _
    change Continuous e.symm
    apply ((columnProject_quotient G m b).restrictPreimage_isOpen (pivotChart_open G I)).continuous_iff.mpr
    apply hc.congr
    intro z
    apply e.injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    exact Subtype.ext (pivotNormalize_eq G I z.val (h z))

end KingWalterExperiment
