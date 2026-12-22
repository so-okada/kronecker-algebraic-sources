import KroneckerBLMMRFlagEvaluation
import KroneckerBLMMRFlagLoci

/-!
# Integral weights at a semistable point

Center the label weights at the slope of the whole support. The resulting
weight is nonpositive on invariant pairs. On every nonzero pair it
vanishes exactly when its jumps have the slope of the whole support.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem SemistableAt.has_weight {m : ℕ} {L R : Finset Label} {A : Blocks m R R}
    {w : Label → ℚ} {c : ℚ} (h : SemistableAt w c A) (hw : Decreasing L w) (hs : R ⊆ L) :
    ∃ θ : Parameter, (∀ U : Spaces R, Invariant A U → θ.wt U ≤ 0) ∧
      (∀ U : Spaces R, U ≠ ⊥ → (θ.wt U = 0 ↔ slope w c (jumps U) = slope w c R)) := by
  obtain ⟨θ, n, hn, hθ⟩ := parameter_for_slope hw c (slope w c R)
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨θ, ?_, ?_⟩
  · intro U hi
    by_cases hu : U = ⊥
    · have hz : jumps (⊥ : Spaces R) = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [card_eq_sizes, size_jumps, size_jumps]
        simp
      simp only [hu, weight_of_jumps, hz, Finset.sum_empty, le_refl]
    have hle : slope w c (jumps U) ≤ slope w c R := by
      by_cases ht : U = ⊤
      · simp only [ht, jumps_top, le_refl]
      · exact h U hi hu ht
    have he : (θ.wt U : ℚ) ≤ 0 := by
      rw [hθ R hs U (jumps_nonempty hu)]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hn'.le (sub_nonpos.mpr hle)) (Nat.cast_nonneg _)
    exact_mod_cast he
  · intro U hu
    have hj := jumps_nonempty hu
    have hp : (0 : ℚ) < (jumps U).card := by exact_mod_cast Finset.card_pos.mpr hj
    have he : (θ.wt U : ℚ) = 0 ↔ slope w c (jumps U) = slope w c R := by
      rw [hθ R hs U hj]
      simp only [mul_eq_zero, hn'.ne', hp.ne', false_or, or_false, sub_eq_zero]
    exact_mod_cast he

end BLMMRPrimitive.Flags
