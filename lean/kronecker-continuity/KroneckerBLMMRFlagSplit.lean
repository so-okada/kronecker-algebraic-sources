import KroneckerBLMMRFlagComplement
import KroneckerBLMMRFlagEvaluation

/-!
# Additivity for complementary filtered subspaces

A splitting at every flag step makes all the ranks in the integral
weight additive. Centering this weight at the ambient slope shows that
if one summand has that slope, then so does its complement.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

private theorem split_rank {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {A B P : Submodule ℂ E} (hi : A ⊓ B = ⊥) (hs : A ⊔ B = P) :
    finrank ℂ A + finrank ℂ B = finrank ℂ P := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hi, hs, finrank_bot, add_zero]

theorem FilteredComplement.weight {R : Finset Label} {U V : Spaces R}
    (h : FilteredComplement U V) (θ : Parameter) :
    θ.wt U + θ.wt V = θ.wt (⊤ : Spaces R) := by
  have hi (t : Bool) : U t ⊓ V t = ⊥ := congrFun h.1 t
  unfold Parameter.wt
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply congrArg₂ (fun a b : ℤ => a + b)
  · refine Finset.sum_congr rfl ?_
    intro t _
    have hs : U t ⊔ V t = (⊤ : Spaces R) t := congrFun h.2.1 t
    rw [← mul_add, ← Nat.cast_add, split_rank (hi t) hs]
  · refine Finset.sum_congr rfl ?_
    intro i _
    have hz : (U i.1 ⊓ stepSpace R i.1 i.2) ⊓ (V i.1 ⊓ stepSpace R i.1 i.2) = ⊥ := by
      refine le_antisymm ?_ bot_le
      rw [← hi i.1]
      exact le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_right inf_le_left)
    have ht : (⊤ : Spaces R) i.1 ⊓ stepSpace R i.1 i.2 = stepSpace R i.1 i.2 :=
      inf_eq_right.mpr le_top
    rw [← mul_add, ← Nat.cast_add, split_rank hz (h.2.2 i.1 i.2), ht]

theorem FilteredComplement.equal_slope {L R : Finset Label} {U V : Spaces R}
    {w : Label → ℚ} {c : ℚ} (h : FilteredComplement U V) (hw : Decreasing L w)
    (hs : R ⊆ L) (hu : U ≠ ⊥) (hv : V ≠ ⊥) (he : slope w c (jumps U) = slope w c R) :
    slope w c (jumps V) = slope w c R := by
  obtain ⟨θ, n, hn, hθ⟩ := parameter_for_slope hw c (slope w c R)
  have htop : θ.wt (⊤ : Spaces R) = 0 := by
    have ht := hθ R hs ⊤ (by rw [jumps_top]; exact (jumps_nonempty hu).mono (jumps_subset U))
    rw [jumps_top, sub_self, mul_zero, zero_mul] at ht
    exact_mod_cast ht
  have hU : θ.wt U = 0 := by
    have ht := hθ R hs U (jumps_nonempty hu)
    rw [he, sub_self, mul_zero, zero_mul] at ht
    exact_mod_cast ht
  have hV := h.weight θ
  rw [hU, zero_add, htop] at hV
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp : (0 : ℚ) < (jumps V).card := by
    exact_mod_cast Finset.card_pos.mpr (jumps_nonempty hv)
  have ht := hθ R hs V (jumps_nonempty hv)
  rw [hV, Int.cast_zero] at ht
  simpa only [mul_eq_zero, hn'.ne', hp.ne', false_or, or_false, sub_eq_zero] using ht.symm

end BLMMRPrimitive.Flags
