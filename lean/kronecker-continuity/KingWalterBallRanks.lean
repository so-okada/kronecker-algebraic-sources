import KingWalterRealCuts
import KingWalterCharts
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Betti numbers in punctured finite-dimensional charts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KingWalterExperiment
open Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem normal_fiber_ranks {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] E) (hL : Function.Surjective L) (B : Set V)
    (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : V) ∈ B) :
    PunctureRanks (B ∩ {v | L v ≠ 0} : Set V) (finrank ℝ E) := by
  let n := finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let f (i : Fin n) : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp L)
  have axes (i : Fin n) : ∃ z : V, f i z = 1 ∧ ∀ j, j ≠ i → f j z = 0 := by
    obtain ⟨z,hz'⟩ := hL (e.symm (Pi.single i 1))
    refine ⟨z, ?_, fun j hj => ?_⟩
    · change e (L z) i = 1
      rw [hz', e.apply_symm_apply, Pi.single_eq_same]
    · change e (L z) j = 0
      rw [hz', e.apply_symm_apply, Pi.single_eq_of_ne hj]
  have he : realCuts f Finset.univ = {v | L v ≠ 0} := by
    ext v
    constructor
    · rintro ⟨i, _, h⟩ hv
      apply h
      change e (L v) i = 0
      rw [hv, map_zero]
      rfl
    · intro h
      by_contra hx
      apply h
      apply e.injective
      rw [map_zero]
      funext i
      by_contra hi
      exact hx ⟨i, Finset.mem_univ i, hi⟩
  have H := realCuts_ranks f axes Finset.univ B hb ho hz
  rw [he, Finset.card_univ, Fintype.card_fin] at H
  exact H

theorem punctured_convex_ranks (B : Set E) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : E) ∈ B) :
    PunctureRanks (B ∩ {v | v ≠ 0} : Set E) (finrank ℝ E) :=
  normal_fiber_ranks (ContinuousLinearMap.id ℝ E) Function.surjective_id B hb ho hz

variable {Y : Type} [TopologicalSpace Y]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem chart_cut {U : Set Y} {W : Set E} (e : U ≃ₜ W)
    (B : Set E) :
    let O := Subtype.val '' ((fun x : U => (e x).val) ⁻¹' B)
    ∀ x : U, x.val ∈ O ↔ (e x).val ∈ B := by
  intro O x
  constructor
  · rintro ⟨z, hz, he⟩
    rw [← (Subtype.ext he : z = x)]
    exact hz
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem chart_punctured_ranks {U : Set Y} {W : Set E} (hu : IsOpen U)
    (hw : IsOpen W) (hw0 : 0 ∈ W) (e : U ≃ₜ W) (y : Y)
    (he : ∀ x : U, (e x).val = 0 ↔ x.val = y) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ ContractibleSpace O ∧
      PunctureRanks (O ∩ {z | z ≠ y} : Set Y) (finrank ℝ E) := by
  obtain ⟨r,hr,hrw⟩ := Metric.isOpen_iff.mp hw 0 hw0
  let B := Metric.ball (0 : E) r
  let O := Subtype.val '' ((fun x : U => (e x).val) ⁻¹' B)
  have ho : IsOpen O := hu.isOpenMap_subtypeVal _
    (Metric.isOpen_ball.preimage (continuous_subtypeVal.comp e.continuous))
  have hsub : O ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hb : B ⊆ W := hrw
  have ho' : ∀ x : U, x.val ∈ O ↔ (e x).val ∈ B := chart_cut e B
  have hy : y ∈ O := by
    let z := e.symm ⟨0,hw0⟩
    have hz : (e z).val = 0 := congrArg Subtype.val (e.apply_symm_apply ⟨0,hw0⟩)
    exact ⟨z, show (e z).val ∈ B by rw [hz]; exact Metric.mem_ball_self hr, (he z).mp hz⟩
  have hO : ContractibleSpace O := by
    have a : (U ∩ O : Set Y) ≃ₜ (W ∩ B : Set E) := restrictIntersection e ho'
    rw [Set.inter_eq_self_of_subset_right hsub, Set.inter_eq_self_of_subset_right hb] at a
    exact a.contractibleSpace_iff.mpr ((convex_ball (0 : E) r).contractibleSpace
      ⟨0,Metric.mem_ball_self hr⟩)
  refine ⟨O, ho, hy, hO, ?_⟩
  have h (x : U) : x.val ∈ O ∩ {z | z ≠ y} ↔ (e x).val ∈ B ∩ {v | v ≠ 0} :=
    and_congr (ho' x) (not_congr (he x).symm)
  have a := restrictIntersection e h
  rw [Set.inter_eq_self_of_subset_right (Set.inter_subset_left.trans hsub),
    Set.inter_eq_self_of_subset_right (Set.inter_subset_left.trans hb)] at a
  exact punctureRanks_homeo a (punctured_convex_ranks B (convex_ball _ _)
    Metric.isOpen_ball (Metric.mem_ball_self hr))

end KingWalterExperiment
