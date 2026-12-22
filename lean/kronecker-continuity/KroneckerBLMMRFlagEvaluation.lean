import KroneckerBLMMRFlagInduced
import KroneckerBLMMRFlagIntegral
import KroneckerBLMMRFlagTelescoping

/-!
# The common integral stability parameter at a wall

On each induced flag the sum of the label weights recovers the sum
of the weighted ranks. Clearing denominators and subtracting the common
slope gives one integral parameter for the two factors and their union.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c d : ℚ}

private theorem terminal_sum (θ : Parameter) (U : Spaces R) :
    (∑ j ∈ jumps U, θ.terminal j.1) =
      ∑ t : Bool, θ.terminal t * (finrank ℂ (U t) : ℤ) := by
  have partSum (t : Bool) :
      (∑ j ∈ part t (jumps U), θ.terminal j.1) = θ.terminal t * (finrank ℂ (U t) : ℤ) := by
    calc
      _ = ∑ _j ∈ part t (jumps U), θ.terminal t :=
        Finset.sum_congr rfl (fun _ h => congrArg θ.terminal (Finset.mem_filter.mp h).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, part_jumps, jumpSet_card, mul_comm]
  have hd : Disjoint (part false (jumps U)) (part true (jumps U)) :=
    Finset.disjoint_left.mpr (fun _ hi hj =>
      Bool.false_ne_true ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  have hu : part false (jumps U) ∪ part true (jumps U) = jumps U := parts_union true _
  have hb : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [hb, Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton,
    ← partSum false, ← partSum true, ← Finset.sum_union hd, hu]

private theorem step_sum (θ : Parameter) (U : Spaces R) (i : Label) :
    (∑ j ∈ jumps U, if j.1 = i.1 ∧ j.2 ≤ i.2 then θ.coeff i else 0) =
      θ.coeff i * (finrank ℂ (U i.1 ⊓ stepSpace R i.1 i.2 : Submodule ℂ (Fibre R i.1)) : ℤ) := by
  have he : (jumps U).filter (fun j => j.1 = i.1 ∧ j.2 ≤ i.2) =
      (part i.1 (jumps U)).filter (fun j => j.2 ≤ i.2) := by
    ext j
    simp only [part, Finset.mem_filter, and_assoc]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, part_jumps, jumpSet_step, mul_comm]

theorem weight_of_jumps (θ : Parameter) (U : Spaces R) :
    θ.wt U = ∑ j ∈ jumps U, (θ.terminal j.1 +
      ∑ i ∈ θ.steps, if j.1 = i.1 ∧ j.2 ≤ i.2 then θ.coeff i else 0) := by
  rw [Finset.sum_add_distrib, terminal_sum, Finset.sum_comm]
  exact congrArg (fun z : ℤ => (∑ t : Bool, θ.terminal t * (finrank ℂ (U t) : ℤ)) + z)
    (Finset.sum_congr rfl (fun i _ => (step_sum θ U i).symm))

theorem parameter_for_slope (hw : Decreasing L w) (c d : ℚ) :
    ∃ (θ : Parameter) (n : ℕ), 0 < n ∧ ∀ R ⊆ L, ∀ U : Spaces R, (jumps U).Nonempty →
      (θ.wt U : ℚ) = (n : ℚ) * (slope w c (jumps U) - d) * (jumps U).card := by
  obtain ⟨n,z,hn,hz⟩ := integral_labels L (fun j => w j + (if j.1 then c else 0) - d)
  have hz' : ∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i.2 < j.2 → z j ≤ z i := by
    intro i hi j hj ht hlt
    have he : (z j : ℚ) ≤ z i := by
      rw [hz i hi, hz j hj, ht]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      linarith only [hw i hi j hj ht hlt]
    exact_mod_cast he
  obtain ⟨θ,hθ⟩ := parameter_exists L z hz'
  refine ⟨θ,n,hn,?_⟩
  intro R hr U hu
  have hs : jumps U ⊆ L := (jumps_subset U).trans hr
  have hwt : θ.wt U = ∑ j ∈ jumps U, z j := by
    rw [weight_of_jumps]
    exact Finset.sum_congr rfl (fun j hj => hθ j (hs hj))
  rw [hwt]
  exact slope_integral_sum hz hs hu

theorem common_parameter (hw : Decreasing L w) (c d : ℚ) :
    ∃ θ : Parameter, ∀ R ∈ family L, slope w c R = d →
      ∀ A : Blocks m R R, θ.Stable A ↔ SlopeStable w c A := by
  obtain ⟨θ,n,hn,hθ⟩ := parameter_for_slope hw c d
  refine ⟨θ,?_⟩
  intro R hr hd A
  obtain ⟨hsub, hne⟩ := mem_family.mp hr
  have hz : θ.wt (⊤ : Spaces R) = 0 := by
    have he := hθ R hsub ⊤ (by rw [jumps_top]; exact hne)
    rw [jumps_top, hd, sub_self, mul_zero, zero_mul] at he
    exact_mod_cast he
  have hs (U : Spaces R) (hu : U ≠ ⊥) :
      θ.wt U < 0 ↔ slope w c (jumps U) < slope w c R := by
    have hU := jumps_nonempty hu
    have hp : (0 : ℚ) < (jumps U).card := by exact_mod_cast Finset.card_pos.mpr hU
    have hp' : (0 : ℚ) < n := by exact_mod_cast hn
    have he : (θ.wt U : ℚ) < 0 ↔ slope w c (jumps U) < slope w c R := by
      rw [hθ R hsub U hU, hd]
      constructor
      · intro h
        by_contra! hge
        exact (not_lt_of_ge (mul_nonneg (mul_nonneg hp'.le (sub_nonneg.mpr hge)) hp.le)) h
      · intro h
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp' (sub_neg.mpr h)) hp
    exact_mod_cast he
  constructor
  · intro h U hi hn' hp
    exact (hs U hn').mp (h.2 U hi hn' hp)
  · intro h
    exact ⟨hz, fun U hi hn' hp => (hs U hn').mpr (h U hi hn' hp)⟩

end BLMMRPrimitive.Flags
end
