import KingWalterSliceChart
import KingWalterNormalForm
import Mathlib.Geometry.Manifold.ChartedSpace

/-! A uniform complex vector space modelling the quotient near every point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli Module

def modelDimension (D : Datum) : ℕ :=
  (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) + 1 -
    (∑ v, D.dimension v * D.dimension v)

abbrev Model (D : Datum) := Fin (modelDimension D) → ℂ

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

theorem slice_dimension_eq (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
    (hF : IsSplitting D M F) (h : Nonzero D) :
    finrank ℂ (SliceSpace D M.val F) = modelDimension D := by
  have hd := slice_dimension D M F h hF
  unfold modelDimension
  omega

include hz P in
theorem centred_chart (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
    (hF : IsSplitting D M F) :
    ∃ (O : Set Y) (W : Set (SliceSpace D M.val F)), IsOpen O ∧ P.project M ∈ O ∧
      IsOpen W ∧ 0 ∈ W ∧ ∃ (e : O ≃ₜ W) (s : O → Representatives D),
        Continuous s ∧ (∀ x : O, P.project (s x) = x.val) ∧
        (∀ x : O, repCoords D (s x) = repCoords D M + (e x).val.val) ∧
        ∀ x : O, (e x).val = 0 ↔ x.val = P.project M := by
  obtain ⟨O,W,ho,hm,hw,hw0,e,he⟩ := slice_chart D hz P M F hF
  choose s hs hx using he
  have hc : Continuous s := by
    have h : Continuous (fun x : O => repCoords D (s x)) := by
      simp_rw [hx]
      exact continuous_const.add
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp e.continuous))
    exact (continuous_induced_rng.mpr h)
  have h0 (x : O) (hx0 : (e x).val = 0) : x.val = P.project M := by
    have h : s x = M := by
      apply Subtype.ext
      change repCoords D (s x) = repCoords D M
      rw [hx, hx0, Submodule.coe_zero, add_zero]
    rw [← hs x, h]
  refine ⟨O,W,ho,hm,hw,hw0,e,s,hc,hs,hx,fun x => ⟨h0 x,fun h => ?_⟩⟩
  let z := e.symm ⟨0,hw0⟩
  have hz0 : (e z).val = 0 := congrArg Subtype.val (e.apply_symm_apply ⟨0,hw0⟩)
  rw [show x = z from Subtype.ext (h.trans (h0 z hz0).symm)]
  exact hz0

include hz P in
theorem model_chart (y : Y) :
    ∃ (O : Set Y) (W : Set (Model D)), IsOpen O ∧ y ∈ O ∧ IsOpen W ∧ 0 ∈ W ∧
      ∃ e : O ≃ₜ W, ∀ x : O, (e x).val = 0 ↔ x.val = y := by
  obtain ⟨M,rfl⟩ := P.quotient.surjective y
  obtain ⟨F,hF⟩ := tangent_splitting D M.val
  obtain ⟨O,W,ho,hm,hw,hw0,e,_,_,_,_,he⟩ := centred_chart D hz P M F hF
  have hd : finrank ℂ (SliceSpace D M.val F) = finrank ℂ (Model D) := by
    rw [slice_dimension_eq D M F hF hz]
    simp [Model]
  let L : SliceSpace D M.val F ≃L[ℂ] Model D :=
    (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let H := L.toHomeomorph
  refine ⟨O,H '' W,ho,hm,H.isOpenMap _ hw,⟨0,hw0,L.map_zero⟩, e.trans (H.image W), ?_⟩
  intro x
  change L (e x).val = 0 ↔ _
  rw [map_eq_zero_iff L L.injective, he]

include hz P in
theorem partial_chart (y : Y) : ∃ e : OpenPartialHomeomorph Y (Model D), y ∈ e.source := by
  obtain ⟨O,W,ho,hy,hw,hw0,e,_⟩ := model_chart D hz P y
  let A : TopologicalSpace.Opens Y := ⟨O,ho⟩
  let C : TopologicalSpace.Opens (Model D) := ⟨W,hw⟩
  let i := A.openPartialHomeomorphSubtypeCoe ⟨⟨y,hy⟩⟩
  let j := C.openPartialHomeomorphSubtypeCoe ⟨⟨0,hw0⟩⟩
  let q : OpenPartialHomeomorph Y (Model D) :=
    (i.symm.transHomeomorph e).trans j
  have h : y ∈ i.target := by
    dsimp only [i]
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hy
  exact ⟨q, h, Set.mem_univ _⟩

include hz P in
theorem quotient_local_model : Nonempty (ChartedSpace (Model D) Y) := by
  choose c hc using partial_chart D hz P
  exact ⟨{ atlas := Set.range c, chartAt := c, mem_chart_source := hc
           chart_mem_atlas := fun y => ⟨y,rfl⟩ }⟩

end KingWalterExperiment
