import StackStretch

/-!
# Interpolation across gaps

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

/-- Translation on the two rays and affine interpolation on every
bounded gap. Only the set of distinct knots enters this condition. -/
structure GapInterpolation (S : Set ℝ) (f : ℝ ≃o ℝ) : Prop where
  empty : S = ∅ → ∀ t, f t = t
  lower : ∀ a ∈ S, (∀ x ∈ S, a ≤ x) → ∀ t ≤ a, f t = f a + (t - a)
  upper : ∀ a ∈ S, (∀ x ∈ S, x ≤ a) → ∀ t ≥ a, f t = f a + (t - a)
  gap : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ x ∈ S, x ≤ a ∨ b ≤ x) →
    ∀ t ∈ Icc a b, f t = f a + (t - a) / (b - a) * (f b - f a)

theorem finite_least_knot {S : Set ℝ} (hs : S.Finite) (hn : S.Nonempty) :
    ∃ a ∈ S, ∀ x ∈ S, a ≤ x := by
  obtain ⟨a, ha, hm⟩ := hs.isCompact.exists_isMinOn hn (continuous_id.continuousOn)
  exact ⟨a, ha, fun _ hx => hm hx⟩

theorem finite_greatest_knot {S : Set ℝ} (hs : S.Finite) (hn : S.Nonempty) :
    ∃ a ∈ S, ∀ x ∈ S, x ≤ a := by
  obtain ⟨a, ha, hm⟩ := hs.isCompact.exists_isMaxOn hn (continuous_id.continuousOn)
  exact ⟨a, ha, fun _ hx => hm hx⟩

theorem GapInterpolation.unique {S : Set ℝ} {f g : ℝ ≃o ℝ}
    (hf : GapInterpolation S f) (hg : GapInterpolation S g)
    (hs : S.Finite) (agree : ∀ x ∈ S, f x = g x) : f = g := by
  ext t
  rcases S.eq_empty_or_nonempty with he | hn
  · exact (hf.empty he t).trans (hg.empty he t).symm
  by_cases low : ∀ x ∈ S, t ≤ x
  · obtain ⟨a, ha, hm⟩ := finite_least_knot hs hn
    rw [hf.lower a ha hm t (low a ha), hg.lower a ha hm t (low a ha), agree a ha]
  by_cases high : ∀ x ∈ S, x ≤ t
  · obtain ⟨b, hb, hm⟩ := finite_greatest_knot hs hn
    rw [hf.upper b hb hm t (high b hb), hg.upper b hb hm t (high b hb), agree b hb]
  push Not at low high
  obtain ⟨x, hx, hxt⟩ := low
  obtain ⟨y, hy, hty⟩ := high
  obtain ⟨a, ha, hm⟩ := finite_greatest_knot (hs.subset (show S ∩ Iic t ⊆ S from inter_subset_left))
    ⟨x, hx, hxt.le⟩
  obtain ⟨b, hb, hn'⟩ := finite_least_knot (hs.subset (show S ∩ Ioi t ⊆ S from inter_subset_left))
    ⟨y, hy, hty⟩
  have hab : a < b := lt_of_le_of_lt ha.2 hb.2
  have ht : t ∈ Icc a b := ⟨ha.2, (show t < b from hb.2).le⟩
  have adj (z) (hz : z ∈ S) : z ≤ a ∨ b ≤ z := by
    rcases le_or_gt z t with h | h
    · exact Or.inl (hm z ⟨hz, h⟩)
    · exact Or.inr (hn' z ⟨hz, h⟩)
  rw [hf.gap a ha.1 b hb.1 hab adj t ht, hg.gap a ha.1 b hb.1 hab adj t ht,
    agree a ha.1, agree b hb.1]

/-- Appending a greatest knot changes only the old upper ray. The new
knot may coincide with its predecessor. -/
theorem GapInterpolation.append {S : Set ℝ} {f : ℝ ≃o ℝ}
    (hf : GapInterpolation S f) {m r : ℝ} (hm : m ∈ S)
    (top : ∀ x ∈ S, x ≤ m) (hr : m ≤ r) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 ↔ b = 0)
    (eq : a = f r - f m) :
    GapInterpolation (insert r S) (f.trans (stretchIso (f m) a b ha hb hz)) := by
  let g := f.trans (stretchIso (f m) a b ha hb hz)
  have val (t) : g t = f m + gapStretch a b (f t - f m) := rfl
  have left (t) (ht : t ≤ m) : g t = f t := by
    rw [val, gapStretch_left ha (sub_nonpos.mpr (f.monotone ht))]
    ring
  have right (t) (ht : r ≤ t) : g t = f m + b + (t - r) := by
    have h : a ≤ f t - f m := eq.le.trans (sub_le_sub_right (f.monotone ht) _)
    rw [val, gapStretch_right ha hz.mp h, eq, hf.upper m hm top t (hr.trans ht),
      hf.upper m hm top r hr]
    ring
  have bound (x) (hx : x ∈ insert r S) : x ≤ r := by
    rcases mem_insert_iff.mp hx with h | h
    · exact h.le
    · exact (top x h).trans hr
  have old (x) (hx : x ∈ insert r S) (h : x ≤ m) : x ∈ S := by
    rcases mem_insert_iff.mp hx with h' | h'
    · exact (le_antisymm h (hr.trans h'.symm.le)).symm ▸ hm
    · exact h'
  change GapInterpolation (insert r S) g
  constructor
  · intro h
    exact ((show (insert r S).Nonempty from ⟨r, mem_insert _ _⟩).ne_empty h).elim
  · intro x hx h t ht
    have hxm := h m (mem_insert_of_mem _ hm)
    rw [left t (ht.trans hxm), left x hxm]
    exact hf.lower x (old x hx hxm) (fun z hz' => h z (mem_insert_of_mem _ hz')) t ht
  · intro x hx h t ht
    have ex := le_antisymm (bound x hx) (h r (mem_insert _ _))
    subst x
    rw [right t ht, right r le_rfl]
    ring
  · intro x hx y hy hxy adj t ht
    rcases le_or_gt y m with hym | hym
    · rw [left t (ht.2.trans hym), left x (hxy.le.trans hym), left y hym]
      exact hf.gap x (old x hx (hxy.le.trans hym)) y (old y hy hym) hxy
        (fun z hz' => adj z (mem_insert_of_mem _ hz')) t ht
    have ey : y = r := (mem_insert_iff.mp hy).resolve_right (fun h => hym.not_ge (top y h))
    subst y
    have xs := (mem_insert_iff.mp hx).resolve_left hxy.ne
    have ex := le_antisymm (top x xs)
      ((adj m (mem_insert_of_mem _ hm)).resolve_right hym.not_ge)
    subst x
    have pa : 0 < a := eq.symm ▸ sub_pos.mpr (f.strictMono hym)
    rw [val t, gapStretch_mid pa (sub_nonneg.mpr (f.monotone ht.1))
      ((sub_le_sub_right (f.monotone ht.2) _).trans eq.ge), left m le_rfl, right r le_rfl,
      eq, hf.upper m hm top t ht.1, hf.upper m hm top r hr]
    ring

/-- An increasing bijection between two finite ordered subsets is unique. -/
theorem GapInterpolation.unique_of_image {S : Set ℝ} {f g : ℝ ≃o ℝ}
    (hf : GapInterpolation S f) (hg : GapInterpolation S g)
    (hs : S.Finite) (eq : f '' S = g '' S) : f = g := by
  apply hf.unique hg hs
  intro t ht
  by_contra h
  let A := {x ∈ S | f x ≠ g x}
  have ha : A.Finite := hs.subset fun _ hx => hx.1
  obtain ⟨x, hx, first⟩ := finite_least_knot ha ⟨t, ht, h⟩
  rcases lt_or_gt_of_ne hx.2 with lt | gt
  · obtain ⟨y, hy, he⟩ := (show f x ∈ g '' S from eq ▸ mem_image_of_mem f hx.1)
    have hlt := g.lt_iff_lt.mp (he.trans_lt lt)
    have heq : f y = g y := by
      by_contra hn
      exact hlt.not_ge (first y ⟨hy, hn⟩)
    exact hlt.ne (f.injective (heq.trans he))
  · obtain ⟨y, hy, he⟩ := (show g x ∈ f '' S from eq.symm ▸ mem_image_of_mem g hx.1)
    have hlt := f.lt_iff_lt.mp (he.trans_lt gt)
    have heq : f y = g y := by
      by_contra hn
      exact hlt.not_ge (first y ⟨hy, hn⟩)
    exact hlt.ne (g.injective (heq.symm.trans he))

end KingDimcaExperiment

#print axioms KingDimcaExperiment.finite_least_knot
#print axioms KingDimcaExperiment.finite_greatest_knot
#print axioms KingDimcaExperiment.GapInterpolation.unique_of_image

#print axioms KingDimcaExperiment.GapInterpolation.unique
#print axioms KingDimcaExperiment.GapInterpolation.append
