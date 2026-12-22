import KroneckerBLMMRFlagLift

/-!
# Affine slopes on nonempty subsets of the flag labels

The slope in Equation (3) of the flag proof notes linked from ../BLMMR-PRIMITIVE.md has rational intercept and rate.
For disjoint supports the slope of the union is the weighted average
of the slopes of the two factors. Crossings can be taken over ℚ.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

def family (L : Finset Label) : Finset (Finset Label) := L.powerset.erase ∅

theorem mem_family {L S : Finset Label} : S ∈ family L ↔ S ⊆ L ∧ S.Nonempty := by
  rw [family, Finset.mem_erase, Finset.mem_powerset, Finset.ne_empty_iff_nonempty, and_comm]

def rate (S : Finset Label) : ℚ := (size true S : ℚ) / S.card

def mean (w : Label → ℚ) (S : Finset Label) : ℚ := (∑ i ∈ S, w i) / S.card

def slope (w : Label → ℚ) (t : ℚ) (S : Finset Label) : ℚ := mean w S + t * rate S

theorem card_eq_sizes (S : Finset Label) : S.card = size false S + size true S := by
  have hd : Disjoint (part false S) (part true S) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hf ht
    have hf' := (Finset.mem_filter.mp hf).2
    have ht' := (Finset.mem_filter.mp ht).2
    exact Bool.false_ne_true (hf'.symm.trans ht')
  have hu : part false S ∪ part true S = S := parts_union true S
  exact (congrArg Finset.card hu).symm.trans (Finset.card_union_of_disjoint hd)

theorem size_union {S T : Finset Label} (h : Disjoint S T) (t : Bool) :
    size t (S ∪ T) = size t S + size t T := by
  have hd : Disjoint (part t S) (part t T) :=
    Finset.disjoint_left.mpr (fun _ hi hj =>
      Finset.disjoint_left.mp h (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1)
  have hu : part t (S ∪ T) = part t S ∪ part t T := by
    ext i
    simp only [part, Finset.mem_filter, Finset.mem_union]
    tauto
  unfold size
  rw [hu, Finset.card_union_of_disjoint hd]

theorem slope_mul_card (w : Label → ℚ) (t : ℚ) {S : Finset Label} (hs : S.Nonempty) :
    slope w t S * S.card = (∑ i ∈ S, w i) + t * size true S := by
  have hn : (S.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  rw [slope, mean, rate, add_mul, div_mul_cancel₀ _ hn, mul_assoc, div_mul_cancel₀ _ hn]

theorem slope_union {w : Label → ℚ} {t : ℚ} {S T : Finset Label}
    (h : Disjoint S T) (hs : S.Nonempty) (ht : T.Nonempty)
    (he : slope w t S = slope w t T) : slope w t S = slope w t (S ∪ T) := by
  have hu : (S ∪ T).Nonempty := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Finset.mem_union.mpr (.inl hi)⟩
  have hn : ((S ∪ T).card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hu).ne'
  apply mul_right_cancel₀ hn
  rw [slope_mul_card w t hu, Finset.card_union_of_disjoint h, Nat.cast_add,
    mul_add, slope_mul_card w t hs, he, slope_mul_card w t ht,
    Finset.sum_union h, size_union h, Nat.cast_add]
  ring

theorem rate_distinct_sizes {S T : Finset Label} (h : rate S ≠ rate T) :
    ¬ ∀ t, size t S = size t T := by
  intro he
  apply h
  unfold rate
  rw [card_eq_sizes S, card_eq_sizes T, he false, he true]

theorem slope_intermediate {w : Label → ℚ} {x y : ℚ} {S T : Finset Label}
    (hxy : x < y) (hx : slope w x S < slope w x T) (hy : slope w y T < slope w y S) :
    ∃ c, x < c ∧ c < y ∧ slope w c S = slope w c T := by
  unfold slope at hx hy ⊢
  have hd : 0 < rate S - rate T := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy.le) hn
    linarith
  refine ⟨(mean w T - mean w S) / (rate S - rate T), ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hd).mpr
    linarith
  · apply (div_lt_iff₀ hd).mpr
    linarith
  · have he := div_mul_cancel₀ (mean w T - mean w S) hd.ne'
    rw [mul_sub] at he
    linarith only [he]

theorem slope_turn {w : Label → ℚ} {x c y : ℚ} {S T : Finset Label}
    (hx : x < c) (hy : c < y) (he : slope w c S = slope w c T) (hr : rate T < rate S) :
    slope w x S < slope w x T ∧ slope w y T < slope w y S := by
  unfold slope at he ⊢
  constructor
  · linarith only [he, mul_pos (sub_pos.mpr hx) (sub_pos.mpr hr)]
  · linarith only [he, mul_pos (sub_pos.mpr hy) (sub_pos.mpr hr)]

end BLMMRPrimitive.Flags
