import KingWalterLocalModel
import KingWalterDiagonalRanks

/-!
At every quotient point a single chart computes the local ranks both for
the puncture and for the deleted diagonal. On this same chart the changes
of coordinates in the normal form are invertible for every pair of points.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace KingWalterExperiment
open Module KroneckerScopedModuli

theorem smaller_chart {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] [Zero E]
    {U : Set Y} {W : Set E} (hu : IsOpen U) (hw0 : 0 ∈ W)
    (e : U ≃ₜ W) (y : Y) (he : ∀ x : U, (e x).val = 0 ↔ x.val = y)
    (B : Set E) (hb : IsOpen B) (hb0 : 0 ∈ B) (hbw : B ⊆ W) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ ∃ (h : O ⊆ U) (a : O ≃ₜ B),
      ∀ x : O, (a x).val = (e ⟨x.val,h x.property⟩).val := by
  let O := Subtype.val '' ((fun x : U => (e x).val) ⁻¹' B)
  have ho : IsOpen O := hu.isOpenMap_subtypeVal _
    (hb.preimage (continuous_subtypeVal.comp e.continuous))
  have h : O ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let i : O → U := fun x => ⟨x.val,h x.property⟩
  let j : B → W := fun v => ⟨v.val,hbw v.property⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  have H (x : U) : x.val ∈ O ↔ (e x).val ∈ B := by
    constructor
    · rintro ⟨z, hz, hx⟩
      rw [← (Subtype.ext hx : z = x)]
      exact hz
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hy : y ∈ O := by
    let z := e.symm ⟨0,hw0⟩
    have hz : (e z).val = 0 := congrArg Subtype.val (e.apply_symm_apply ⟨0,hw0⟩)
    rw [← (he z).mp hz, H, hz]
    exact hb0
  let g : B → O := fun v => ⟨(e.symm (j v)).val, (H _).mpr (by
    rw [e.apply_symm_apply]; exact v.property)⟩
  let f : O → B := fun x => ⟨(e (i x)).val,(H (i x)).mp x.property⟩
  let a : O ≃ₜ B :=
    { toFun := f
      invFun := g
      left_inv := fun x => Subtype.ext (congrArg (fun a : U => a.val) (e.symm_apply_apply (i x)))
      right_inv := fun v => Subtype.ext (congrArg (fun a : W => a.val) (e.apply_symm_apply (j v)))
      continuous_toFun := (continuous_subtypeVal.comp (e.continuous.comp hi)).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp (e.symm.continuous.comp hj)).subtype_mk _ }
  exact ⟨O,ho,hy,h,a,fun _ => rfl⟩

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

include hz in
theorem normal_chart (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
    (hF : IsSplitting D M F) :
    ∃ (O : Set Y) (B : Set (SliceSpace D M.val F)), IsOpen O ∧ P.project M ∈ O ∧
      IsOpen B ∧ 0 ∈ B ∧ Convex ℝ B ∧ ∃ (a : O ≃ₜ B) (s : O → Representatives D),
      Continuous s ∧ (∀ x : O, P.project (s x) = x.val) ∧
      (∀ x : O, (a x).val = 0 ↔ x.val = P.project M) ∧
      ∀ x y : O,
        IsUnit (straightener D M F ((a x).val.val,(a y).val.val)) ∧
        ∀ (c : ℂ) (k : OrbitSpace D M),
          pairedComplex D (repCoords D (s x),repCoords D (s y)) (sumSource D M F (c,k)) =
            straightener D M F ((a x).val.val,(a y).val.val)
              (sumTarget D M F (c • ((a x).val - (a y).val),k)) := by
  obtain ⟨U,W,hu,hm,hw,hw0,e,r,hr,hp,hx,he⟩ := centred_chart D hz P M F hF
  obtain ⟨V,hv,hv0,hunit⟩ := straightener_units D M F
  let T := SliceSpace D M.val F
  have ht : IsOpen (W ∩ (Subtype.val : T → ArrowCoords D) ⁻¹' V) :=
    hw.inter (hv.preimage continuous_subtypeVal)
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp ht 0 ⟨hw0,hv0⟩
  let B := Metric.ball (0 : T) d
  have hbw : B ⊆ W := fun _ h => (hb h).1
  obtain ⟨O,ho,hy,h,a,ha⟩ := smaller_chart hu hw0 e (P.project M) he B
    Metric.isOpen_ball (Metric.mem_ball_self hd) hbw
  let i : O → U := fun x => ⟨x.val,h x.property⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  refine ⟨O,B,ho,hy,Metric.isOpen_ball,Metric.mem_ball_self hd,convex_ball _ _,a,r ∘ i,
    hr.comp hi, fun x => hp (i x), fun x => ?_, fun x y => ?_⟩
  · rw [ha]
    exact he (i x)
  · refine ⟨hunit _ (hb (a x).property).2 _ (hb (a y).property).2, fun c k => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hx, hx, ha, ha]
    exact local_block_formula D M F hF (e (i x)).val (e (i y)).val c k

include hz P in
theorem quotient_local_ranks (y : Y) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ ContractibleSpace O ∧
      PunctureRanks (O ∩ {z | z ≠ y} : Set Y) (2 * modelDimension D) ∧
      PunctureRanks (OffDiagonal O) (2 * modelDimension D) := by
  obtain ⟨M,rfl⟩ := P.quotient.surjective y
  obtain ⟨F,hF⟩ := tangent_splitting D M.val
  obtain ⟨O,B,ho,hm,hb,hz0,hc,a,_,_,_,he,_⟩ := normal_chart D hz P M F hF
  refine ⟨O,ho,hm,a.contractibleSpace_iff.mpr (hc.contractibleSpace ⟨0,hz0⟩), ?_⟩
  rw [← slice_dimension_eq D M F hF hz, ← finrank_real_of_complex]
  have h (x : O) : x.val ∈ {z | z ≠ P.project M} ↔ (a x).val ∈ {z | z ≠ 0} :=
    not_congr (he x).symm
  exact ⟨punctureRanks_homeo (restrictIntersection a h) (punctured_convex_ranks B hc hb hz0),
    punctureRanks_homeo (offDiagonalHomeo a) (diagonal_convex_ranks B hc hb hz0)⟩

end KingWalterExperiment
