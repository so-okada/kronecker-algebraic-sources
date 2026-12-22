import KroneckerBLMMREulerProduct
import Mathlib.Analysis.Convex.Contractible

/-!
# Removing the axis in an open convex chart

Project to the transverse coordinate. A small ball in the transverse
slice gives a return map that shrinks each vector by a positive scalar.
The two straight-line homotopies stay off the axis because their
transverse coordinates stay on the same open ray.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped ContinuousMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem segment_homotopic {D : Set E} (f : C(↥D, ↥D))
    (h : ∀ (p : D) (t : unitInterval), (1 - t.val) • (f p).val + t.val • p.val ∈ D) :
    ContinuousMap.Homotopic f (ContinuousMap.id D) := by
  let H : unitInterval × ↥D → ↥D := fun z =>
    ⟨(1 - z.1.val) • (f z.2).val + z.1.val • z.2.val, h z.2 z.1⟩
  have hH : Continuous H := by unfold H; fun_prop
  refine ⟨⟨⟨H, hH⟩, ?_, ?_⟩⟩
  · intro p
    apply Subtype.ext
    change (1 - (0 : ℝ)) • (f p).val + (0 : ℝ) • p.val = (f p).val
    simp
  · intro p
    apply Subtype.ext
    change (1 - (1 : ℝ)) • (f p).val + (1 : ℝ) • p.val = p.val
    simp

private theorem ray_segment {a : ℝ} (ha : 0 < a) {v : F} (hv : v ≠ 0)
    (t : unitInterval) : (1 - t.val) • (a • v) + t.val • v ≠ 0 := by
  have hp : 0 < (1 - t.val) * a + t.val := by
    rcases t.property.1.eq_or_lt with he | h
    · rw [← he, sub_zero, one_mul, add_zero]
      exact ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le) h
  rw [smul_smul, ← add_smul]
  exact smul_ne_zero hp.ne' hv

/-- Removing the axis from an open convex set meeting it has the homotopy
type of the punctured transverse vector space. -/
theorem convex_punctured {U : Set (E × F)} (ho : IsOpen U) (hc : Convex ℝ U)
    {x : E} (hx : (x, (0 : F)) ∈ U) :
    Nonempty (({p : E × F | p ∈ U ∧ p.2 ≠ 0} : Set (E × F)) ≃ₕ
      ({v : F | v ≠ 0} : Set F)) := by
  have hu : IsOpen ((fun v : F => (x, v)) ⁻¹' U) :=
    ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 hx
  let c : F → ℝ := fun v => δ / (1 + ‖v‖)
  have hd (v : F) : 0 < 1 + ‖v‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  have hp (v : F) : 0 < c v := div_pos hδ (hd v)
  have hcont : Continuous c :=
    continuous_const.div (continuous_const.add continuous_id.norm) (fun v => (hd v).ne')
  have hmem (v : F) : (x, c v • v) ∈ U := by
    have hsmall : c v • v ∈ Metric.ball (0 : F) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hp v)]
      rw [show c v = δ / (1 + ‖v‖) from rfl, div_mul_eq_mul_div]
      exact (div_lt_iff₀ (hd v)).mpr (by nlinarith)
    exact hball hsmall
  let D := {p : E × F | p ∈ U ∧ p.2 ≠ 0}
  let V := {v : F | v ≠ 0}
  let f : C(↥D, ↥V) :=
    ⟨fun p => ⟨p.val.2, p.property.2⟩, continuous_subtypeVal.snd.subtype_mk _⟩
  let g : C(↥V, ↥D) :=
    ⟨fun v => ⟨(x, c v.val • v.val), hmem v.val, smul_ne_zero (hp v.val).ne' v.property⟩,
      (continuous_const.prodMk
        ((hcont.comp continuous_subtypeVal).smul continuous_subtypeVal)).subtype_mk _⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply segment_homotopic
    intro p t
    refine ⟨hc (g (f p)).property.1 p.property.1 (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel _ _), ?_⟩
    exact ray_segment (hp p.val.2) p.property.2 t
  · apply segment_homotopic
    intro v t
    exact ray_segment (hp v.val) v.property t

end BLMMRPrimitive.Flags
end
