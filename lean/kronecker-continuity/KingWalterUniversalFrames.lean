import KingWalterArrowGraph
import KingWalterPivotChart

/-! Frames and continuous transition matrices for the universal quotient bundle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

variable (G : Geometry)

def universalFrame (I : Pivot m b) (x : pivotChart G I) : FullColumns m b :=
  sliceFull I ((pivotHomeo G I).symm x)

theorem universalFrame_continuous (I : Pivot m b) : Continuous (universalFrame G I) :=
  (show Continuous (sliceFull I) from continuous_subtypeVal.subtype_mk _).comp
    (pivotHomeo G I).symm.continuous

theorem universalFrame_project (I : Pivot m b) (x : pivotChart G I) :
    columnProject G m b (universalFrame G I x) = x.val :=
  congrArg Subtype.val ((pivotHomeo G I).apply_symm_apply x)

theorem minor_coordinates (I : Pivot m b) (x : pivotChart G I) (w : FullColumns m b)
    (hw : columnProject G m b w = x.val) :
    hasPivot I w.val ∧ ∀ l, pivotMinor I w.val *ᵥ (universalFrame G I x).val l = w.val l := by
  obtain ⟨A,hA⟩ := (columnProject_fibers G _ _).mp ((universalFrame_project G I x).trans hw.symm)
  have he := pivotMinor_change I _ _ _ hA
  have h1 : pivotMinor I (universalFrame G I x).val = 1 :=
    ((pivotHomeo G I).symm x).property
  rw [h1,mul_one] at he
  unfold hasPivot
  rw [he]
  exact ⟨A.isUnit,hA⟩

def universalChange (I J : Pivot m b) (x : G.space (datum m 1 b)) : (SquareMatrix b)ˣ := by
  classical
  exact if h : x ∈ pivotChart G I ∩ pivotChart G J then
    (show IsUnit (pivotMinor I (universalFrame G J ⟨x,h.2⟩).val) from
      (minor_coordinates G I ⟨x,h.1⟩ _ (universalFrame_project G J ⟨x,h.2⟩)).1).unit
  else 1

theorem universalChange_eq (I J : Pivot m b) (x : G.space (datum m 1 b))
    (hi : x ∈ pivotChart G I) (hj : x ∈ pivotChart G J) :
    (universalChange G I J x).val = pivotMinor I (universalFrame G J ⟨x,hj⟩).val := by
  unfold universalChange
  simp only [dite_eq_left (show x ∈ pivotChart G I ∩ pivotChart G J from ⟨hi,hj⟩)]
  rfl

theorem universalChange_apply (I J : Pivot m b) (x : G.space (datum m 1 b))
    (hi : x ∈ pivotChart G I) (hj : x ∈ pivotChart G J) (l : Fin m) :
    (universalChange G I J x).val *ᵥ (universalFrame G I ⟨x,hi⟩).val l =
      (universalFrame G J ⟨x,hj⟩).val l := by
  rw [universalChange_eq G I J x hi hj]
  exact (minor_coordinates G I ⟨x,hi⟩ _ (universalFrame_project G J ⟨x,hj⟩)).2 l

theorem universalChange_continuous (I J : Pivot m b) :
    ContinuousOn (fun x => (universalChange G I J x).val) (pivotChart G I ∩ pivotChart G J) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p : (pivotChart G I ∩ pivotChart G J : Set _) → pivotChart G J :=
    fun x => ⟨x.val,x.property.2⟩
  have hp : Continuous p := continuous_subtypeVal.subtype_mk _
  exact ((pivotMinor_continuous I).comp (continuous_subtypeVal.comp
    ((universalFrame_continuous G J).comp hp))).congr fun x =>
      (universalChange_eq G I J x.val x.property.1 x.property.2).symm

theorem universalChange_self (I : Pivot m b) (x : G.space (datum m 1 b))
    (hi : x ∈ pivotChart G I) : universalChange G I I x = 1 := by
  apply Units.ext
  rw [universalChange_eq G I I x hi hi]
  exact ((pivotHomeo G I).symm ⟨x,hi⟩).property

theorem universalChange_comp (I J K : Pivot m b) (x : G.space (datum m 1 b))
    (hi : x ∈ pivotChart G I) (hj : x ∈ pivotChart G J) (hk : x ∈ pivotChart G K) :
    universalChange G I K x = universalChange G J K x * universalChange G I J x := by
  apply Units.ext
  apply determined_by_columns (universalFrame G I ⟨x,hi⟩)
  intro l
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, universalChange_apply G I J x hi hj,
    universalChange_apply G J K x hj hk, universalChange_apply G I K x hi hk]

end KingWalterExperiment
