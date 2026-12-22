import KroneckerBLMMRFlagWallFactors

/-!
# Extensions of two stable factors at the wall

The integral weight is supermodular. We can therefore control every
invariant subspace by the two intervals below and above the distinguished
subspace. At equality any other proper pair of wall slope is complementary.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R : Finset Label} {w : Label → ℚ} {c : ℚ} {A : Blocks m R R}
    {U V : Spaces R}

private theorem weight_test (hw : Decreasing L w) (hr : R ⊆ L) :
    ∃ θ : Parameter, θ.wt (⊥ : Spaces R) = 0 ∧ θ.wt (⊤ : Spaces R) = 0 ∧
      ∀ W : Spaces R, W ≠ ⊥ →
        (θ.wt W < 0 ↔ slope w c (jumps W) < slope w c R) ∧
        (θ.wt W = 0 ↔ slope w c (jumps W) = slope w c R) := by
  obtain ⟨θ,n,hn,hθ⟩ := parameter_for_slope hw c (slope w c R)
  have hz : jumps (⊥ : Spaces R) = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [card_eq_sizes, size_jumps, size_jumps]
    simp
  have hb : θ.wt (⊥ : Spaces R) = 0 := by rw [weight_of_jumps,hz,Finset.sum_empty]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨θ,hb,?_,?_⟩
  · by_cases h : (⊤ : Spaces R) = ⊥
    · rw [h,hb]
    have he := hθ R hr ⊤ (jumps_nonempty h)
    rw [jumps_top,sub_self,mul_zero,zero_mul] at he
    exact_mod_cast he
  · intro W h
    have hj := jumps_nonempty h
    have hp : (0 : ℚ) < (jumps W).card := by exact_mod_cast Finset.card_pos.mpr hj
    have he : ((θ.wt W : ℚ) < 0 ↔ slope w c (jumps W) < slope w c R) ∧
        ((θ.wt W : ℚ) = 0 ↔ slope w c (jumps W) = slope w c R) := by
      rw [hθ R hr W hj]
      constructor
      · constructor
        · intro hneg
          by_contra! hge
          exact (not_lt_of_ge (mul_nonneg
            (mul_nonneg hn'.le (sub_nonneg.mpr hge)) hp.le)) hneg
        · intro hlt
          exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn' (sub_neg.mpr hlt)) hp
      · simp only [mul_eq_zero, hn'.ne', hp.ne', false_or, or_false, sub_eq_zero]
    exact_mod_cast he

theorem StableFactors.semistable (h : StableFactors w c A U)
    (hw : Decreasing L w) (hr : R ⊆ L) :
    SemistableAt w c A ∧
      ∀ V, WallSubobject w c A V → V ≠ U → U ⊓ V = ⊥ ∧ U ⊔ V = ⊤ := by
  obtain ⟨θ,hb,ht,hθ⟩ := weight_test (c := c) hw hr
  have hu := (hθ U h.1.2.1).2.mpr h.1.2.2.2
  have bound (W : Spaces R) (hi : Invariant A W) (hc : W ≤ U ∨ U ≤ W) :
      θ.wt W ≤ 0 ∧ (θ.wt W = 0 → W = ⊥ ∨ W = U ∨ W = ⊤) := by
    by_cases hn : W = ⊥
    · exact ⟨le_of_eq (by rw [hn,hb]),fun _ => Or.inl hn⟩
    by_cases hp : W = ⊤
    · exact ⟨le_of_eq (by rw [hp,ht]),fun _ => .inr (.inr hp)⟩
    by_cases he : W = U
    · exact ⟨le_of_eq (by rw [he,hu]),fun _ => .inr (.inl he)⟩
    have hl := (hθ W hn).1.mpr (h.apart hi hn hp he hc)
    exact ⟨hl.le,fun e => (hl.ne e).elim⟩
  have allV (W : Spaces R) (hi : Invariant A W) :
      θ.wt W ≤ 0 ∧ (θ.wt W = 0 → θ.wt (U ⊓ W) = 0 ∧ θ.wt (U ⊔ W) = 0) := by
    have lo := (bound _ (h.1.1.inf hi) (.inl inf_le_left)).1
    have up := (bound _ (h.1.1.sup hi) (.inr le_sup_left)).1
    have he := θ.supermodular U W
    omega
  constructor
  · intro W hi hn _
    rcases (allV W hi).1.eq_or_lt with he | hl
    · exact ((hθ W hn).2.mp he).le
    · exact ((hθ W hn).1.mp hl).le
  · intro W wh hw'
    obtain ⟨lo,up⟩ := (allV W wh.1).2 ((hθ W wh.2.1).2.mpr wh.2.2.2)
    have hnu : ¬ (W ≤ U ∨ U ≤ W) := fun he =>
      (h.apart wh.1 wh.2.1 wh.2.2.1 hw' he).ne wh.2.2.2
    constructor
    · rcases (bound _ (h.1.1.inf wh.1) (.inl inf_le_left)).2 lo with he | he | he
      · exact he
      · exact (hnu (.inr (he.ge.trans inf_le_right))).elim
      · exact (h.1.2.2.1 (top_unique (he.ge.trans inf_le_left))).elim
    · rcases (bound _ (h.1.1.sup wh.1) (.inr le_sup_left)).2 up with he | he | he
      · exact (h.1.2.1 (bot_unique (le_sup_left.trans he.le))).elim
      · exact (hnu (.inl (le_sup_right.trans he.le))).elim
      · exact he

end BLMMRPrimitive.Flags
