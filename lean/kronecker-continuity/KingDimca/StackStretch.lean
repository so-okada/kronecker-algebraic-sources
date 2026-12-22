import CompactCollar
import TauCeti.Geometry.RealAlgebraic.CAD.Basic

/-!
# Stretching stacks

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment

/-- Rescale [0,a] to [0,b], with translation on each complementary ray.
The clipped coefficient stays bounded even when a tends to zero. -/
def gapStretch (a b t : ℝ) : ℝ :=
  min t 0 + min (max (t / a) 0) 1 * b + max (t - a) 0

theorem gapStretch_left {a b t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 0) :
    gapStretch a b t = t := by
  rw [gapStretch, min_eq_left ht, max_eq_right (div_nonpos_of_nonpos_of_nonneg ht ha),
    min_eq_left zero_le_one, max_eq_right (sub_nonpos.mpr (ht.trans ha))]
  ring

theorem gapStretch_right {a b t : ℝ} (ha : 0 ≤ a) (hz : a = 0 → b = 0) (ht : a ≤ t) :
    gapStretch a b t = b + (t - a) := by
  rw [gapStretch, min_eq_right (ha.trans ht), max_eq_left (sub_nonneg.mpr ht)]
  rcases ha.eq_or_lt with he | hp
  · simp [hz he.symm]
  · have h : 1 ≤ t / a := (one_le_div hp).mpr ht
    rw [min_eq_right (h.trans (le_max_left _ _)), one_mul, zero_add]

theorem gapStretch_mid {a b t : ℝ} (ha : 0 < a) (hl : 0 ≤ t) (hr : t ≤ a) :
    gapStretch a b t = t / a * b := by
  rw [gapStretch, min_eq_right hl, max_eq_left (div_nonneg hl ha.le),
    min_eq_left ((div_le_one ha).mpr hr), max_eq_right (sub_nonpos.mpr hr), zero_add, add_zero]

theorem gapStretch_inverse {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 ↔ b = 0)
    (t : ℝ) : gapStretch b a (gapStretch a b t) = t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [gapStretch_left ha ht, gapStretch_left hb ht]
  rcases le_or_gt a t with hr | hr
  · rw [gapStretch_right ha hz.mp hr, gapStretch_right hb hz.mpr (le_add_of_nonneg_right
      (sub_nonneg.mpr hr))]
    ring
  have pa := ht.trans hr
  have pb := hb.lt_of_ne (Ne.symm (mt hz.mpr pa.ne'))
  rw [gapStretch_mid pa ht.le hr.le, gapStretch_mid pb
    (mul_nonneg (div_nonneg ht.le ha) hb) (mul_le_of_le_one_left hb ((div_le_one pa).mpr hr.le))]
  field_simp

theorem gapStretch_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Monotone (gapStretch a b) := by
  intro t u h
  exact add_le_add (add_le_add (min_le_min h le_rfl)
    (mul_le_mul_of_nonneg_right (min_le_min (max_le_max (div_le_div_of_nonneg_right h ha)
      le_rfl) le_rfl) hb)) (max_le_max (sub_le_sub_right h a) le_rfl)

/-- Joint continuity includes the simultaneous collision of both endpoints. -/
theorem continuous_gapStretch {X : Type} [TopologicalSpace X] {a b t : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (ct : Continuous t)
    (hb : ∀ x, 0 ≤ b x) (hz : ∀ x, a x = 0 → b x = 0) :
    Continuous fun x => gapStretch (a x) (b x) (t x) := by
  let w := fun x => min (max (t x / a x) 0) 1 * b x
  have cw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : a x = 0
    · have eq : w x = 0 := by simp [w, hz x hx]
      rw [ContinuousAt, eq]
      have lim := cb.continuousAt (x := x)
      rw [ContinuousAt, hz x hx] at lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun y => mul_nonneg (le_min (le_max_right _ _) zero_le_one) (hb y))
        (fun y => mul_le_of_le_one_left (hb y) (min_le_right _ _))
    · exact ((((ct.continuousAt.div ca.continuousAt hx).max continuousAt_const).min
        continuousAt_const).mul cb.continuousAt)
  exact ((ct.min continuous_const).add cw).add ((ct.sub ca).max continuous_const)

/-- Stretch about a moving lower endpoint. -/
def stretchIso (p a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 ↔ b = 0) : ℝ ≃o ℝ where
  toFun t := p + gapStretch a b (t - p)
  invFun t := p + gapStretch b a (t - p)
  left_inv t := by
    change p + gapStretch b a (p + gapStretch a b (t - p) - p) = t
    rw [add_sub_cancel_left, gapStretch_inverse ha hb hz]; ring
  right_inv t := by
    change p + gapStretch a b (p + gapStretch b a (t - p) - p) = t
    rw [add_sub_cancel_left, gapStretch_inverse hb ha hz.symm]; ring
  map_rel_iff' := by
    intro s t
    change p + gapStretch a b (s - p) ≤ p + gapStretch a b (t - p) ↔ s ≤ t
    rw [add_le_add_iff_left]
    constructor
    · intro h
      have hh := gapStretch_mono hb ha h
      rwa [gapStretch_inverse ha hb hz, gapStretch_inverse ha hb hz, sub_le_sub_iff_right] at hh
    · exact fun h => gapStretch_mono ha hb (sub_le_sub_right h p)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.gapStretch_left
#print axioms KingDimcaExperiment.gapStretch_right
#print axioms KingDimcaExperiment.gapStretch_mid
#print axioms KingDimcaExperiment.gapStretch_inverse
#print axioms KingDimcaExperiment.gapStretch_mono
#print axioms KingDimcaExperiment.continuous_gapStretch

#print axioms KingDimcaExperiment.stretchIso
