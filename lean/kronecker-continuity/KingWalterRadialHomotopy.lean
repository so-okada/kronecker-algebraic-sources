import KingWalterDiagonalRanks
import Mathlib.Topology.Homotopy.Equiv

/-! A straight-line homotopy in a convex set avoiding the kernel of a linear map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace KingWalterExperiment
open scoped unitInterval

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev normalComplement (B : Set V) (L : V →L[ℝ] E) := (B ∩ {x | L x ≠ 0} : Set V)

theorem ray_homotopy (B : Set V) (hb : Convex ℝ B) (L : V →L[ℝ] E)
    (f : C(normalComplement B L,normalComplement B L))
    (hf : ∀ x, ∃ a : ℝ, 0 < a ∧ L (f x).val = a • L x.val) :
    f.Homotopic (ContinuousMap.id _) := by
  let H (p : I × normalComplement B L) :=
    (1 - p.1.val) • (f p.2).val + p.1.val • p.2.val
  have hc : Continuous H := by
    have ht : Continuous (fun p : I × normalComplement B L => p.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub ht).smul
      (continuous_subtypeVal.comp (f.continuous.comp continuous_snd))).add
        (ht.smul (continuous_subtypeVal.comp continuous_snd))
  have hm (p : I × normalComplement B L) : H p ∈ normalComplement B L := by
    have hl := p.1.property.1
    have hu := p.1.property.2
    obtain ⟨a,ha,he⟩ := hf p.2
    refine ⟨hb (f p.2).property.1 p.2.property.1 (sub_nonneg.mpr hu) hl (sub_add_cancel _ _),?_⟩
    have hp : 0 < (1 - p.1.val) * a + p.1.val := by
      rcases hu.eq_or_lt with h | h
      · rw [h]; norm_num
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) hl
    change L (H p) ≠ 0
    unfold H
    rw [map_add,map_smul,map_smul,he,smul_smul,← add_smul]
    exact smul_ne_zero hp.ne' p.2.property.2
  refine ⟨{ toFun := fun p => ⟨H p,hm p⟩
            continuous_toFun := hc.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simp [H]
  · intro x
    apply Subtype.ext
    simp [H]

def shrinkFactor (d : ℝ) (v : V) : ℝ := d / (1 + ‖v‖)

omit [NormedSpace ℝ V] in
theorem shrinkFactor_pos {d : ℝ} (hd : 0 < d) (v : V) : 0 < shrinkFactor d v := by
  unfold shrinkFactor
  positivity

omit [NormedSpace ℝ V] in
theorem shrinkFactor_continuous (d : ℝ) : Continuous (fun v : V => shrinkFactor d v) :=
  continuous_const.div (continuous_const.add continuous_norm) (fun v => by change 1 + ‖v‖ ≠ 0; positivity)

theorem shrinkFactor_mem {d : ℝ} (hd : 0 < d) (v : V) :
    shrinkFactor d v • v ∈ Metric.ball (0 : V) d := by
  rw [Metric.mem_ball, dist_zero_right,norm_smul,Real.norm_of_nonneg (shrinkFactor_pos hd v).le]
  unfold shrinkFactor
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

end KingWalterExperiment
