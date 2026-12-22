import KroneckerBLMMRFlagEvaluation
import KroneckerBLMMRFlagSides

/-!
# Integral stability at a regular parameter

Center the weights at the slope of the given support and clear the
denominators there. Strict decrease gives positive coefficients on
precisely those steps. A proper nonzero pair of subspaces of weight
zero would split the support into two disjoint parts of equal slope.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {R L : Finset Label} {w : Label → ℚ} {x : ℚ}

private theorem proper_slope_ne (hg : Generic L w) (hx : x ∉ times L w)
    (hr : R ⊆ L) {S : Finset Label} (hn : S.Nonempty) (hs : S ⊆ R) (hp : S ≠ R) :
    slope w x S ≠ slope w x R := by
  let T := R \ S
  have hu : S ∪ T = R := by
    unfold T
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hs]
  have hd : Disjoint S T :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have ht : T.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro he
    rw [he, Finset.union_empty] at hu
    exact hp hu
  have hS : S ∈ family L := mem_family.mpr ⟨hs.trans hr, hn⟩
  have hT : T ∈ family L := mem_family.mpr ⟨fun _ hi => hr (Finset.mem_sdiff.mp hi).1, ht⟩
  intro he
  apply regular_ne hg hx S hS T hT hd
  apply le_antisymm
  · exact (slope_partition_le_iff hd hn ht hu).mp he.le
  · exact le_of_not_gt fun hlt =>
      (not_lt_of_ge he.ge) ((slope_partition_iff hd hn ht hu).mpr hlt)

theorem regular_parameter (hw : Decreasing L w) (hg : Generic L w) (hx : x ∉ times L w)
    (hr : R ∈ family L) :
    ∃ θ : Parameter, θ.steps = R ∧ (∀ i ∈ θ.steps, 0 < θ.coeff i) ∧
      θ.wt (⊤ : Spaces R) = 0 ∧
      (∀ U : Spaces R, U ≠ ⊥ → U ≠ ⊤ → θ.wt U ≠ 0) ∧
      ∀ m (A : Blocks m R R), θ.Stable A ↔ SlopeStable w x A := by
  obtain ⟨hsub, hne⟩ := mem_family.mp hr
  obtain ⟨n, z, hn, hz⟩ := integral_labels R
    (fun j => w j + (if j.1 then x else 0) - slope w x R)
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hz' : ∀ i ∈ R, ∀ j ∈ R, i.1 = j.1 → i.2 < j.2 → z j < z i := by
    intro i hi j hj ht hlt
    have he : (z j : ℚ) < z i := by
      rw [hz i hi, hz j hj, ht]
      apply mul_lt_mul_of_pos_left _ hn'
      linarith only [hw i (hsub hi) j (hsub hj) ht hlt]
    exact_mod_cast he
  obtain ⟨θ, hsteps, hpos, hθ⟩ := strict_parameter_exists R z hz'
  have hwt (U : Spaces R) (hu : (jumps U).Nonempty) :
      (θ.wt U : ℚ) = (n : ℚ) * (slope w x (jumps U) - slope w x R) * (jumps U).card := by
    have he : θ.wt U = ∑ j ∈ jumps U, z j := by
      rw [weight_of_jumps]
      exact Finset.sum_congr rfl (fun j hj => hθ j (jumps_subset U hj))
    rw [he]
    exact slope_integral_sum hz (jumps_subset U) hu
  have htop : θ.wt (⊤ : Spaces R) = 0 := by
    have he := hwt ⊤ (by rw [jumps_top]; exact hne)
    rw [jumps_top, sub_self, mul_zero, zero_mul] at he
    exact_mod_cast he
  refine ⟨θ, hsteps, hpos, htop, ?_, ?_⟩
  · intro U hu hp hz₀
    have hj := jumps_nonempty hu
    have hd := proper_slope_ne hg hx hsub hj (jumps_subset U) (jumps_proper hp)
    have hc : (0 : ℚ) < (jumps U).card := by exact_mod_cast Finset.card_pos.mpr hj
    have he := hwt U hj
    rw [hz₀, Int.cast_zero] at he
    exact (mul_ne_zero (mul_ne_zero hn'.ne' (sub_ne_zero.mpr hd)) hc.ne') he.symm
  · have hs (U : Spaces R) (hu : U ≠ ⊥) :
        θ.wt U < 0 ↔ slope w x (jumps U) < slope w x R := by
      have hj := jumps_nonempty hu
      have hc : (0 : ℚ) < (jumps U).card := by exact_mod_cast Finset.card_pos.mpr hj
      have he : (θ.wt U : ℚ) < 0 ↔ slope w x (jumps U) < slope w x R := by
        rw [hwt U hj]
        constructor
        · intro h
          by_contra! hge
          exact (not_lt_of_ge (mul_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hge)) hc.le)) h
        · intro h
          exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn' (sub_neg.mpr h)) hc
      exact_mod_cast he
    intro m A
    constructor
    · intro h U hi hu hp
      exact (hs U hu).mp (h.2 U hi hu hp)
    · intro h
      exact ⟨htop, fun U hi hu hp => (hs U hu).mpr (h U hi hu hp)⟩

end BLMMRPrimitive.Flags
