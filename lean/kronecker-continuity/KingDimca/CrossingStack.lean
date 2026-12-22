import MonicStackProduct

/-!
# Crossings of sections in a stack

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

variable {X : Type} [TopologicalSpace X]

/-- For every marked point, some continuous test vanishes simply in the
vertical direction there. Its entire zero locus must be marked. The test
may depend on the point and its sign can be chosen freely. -/
def SimpleVerticalZeros (G : Set (X × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ G → ∃ p : C(X × ℝ, ℝ), (∀ z, p z = 0 → z ∈ G) ∧
    ∃ q : C(ℝ, ℝ), 0 < q t ∧ ∀ s, p (x, s) = (s - t) * q s

/-- Each vertical open neighborhood of a marked point meets every
sufficiently nearby fiber. The witness follows from a sign change. -/
theorem nearby_vertical_zeros {G : Set (X × ℝ)} (hg : SimpleVerticalZeros G)
    {x : X} {t : ℝ} (h : (x, t) ∈ G) {O : Set (X × ℝ)}
    (ho : IsOpen O) (hx : (x, t) ∈ O) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, ∃ s, (y, s) ∈ O ∩ G := by
  obtain ⟨p, hp, q, hq, eq⟩ := hg x t h
  have hv : IsOpen {s : ℝ | (x, s) ∈ O ∧ 0 < q s} :=
    (show IsOpen ((fun s : ℝ => (x, s)) ⁻¹' O) from
      ho.preimage (continuous_const.prodMk continuous_id)).inter
      (show IsOpen {s | 0 < q s} from isOpen_lt continuous_const q.continuous)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hv t ⟨hx, hq⟩
  let a := t - r / 2
  let b := t + r / 2
  have ha : a < t := by unfold a; linarith
  have hb' : t < b := by unfold b; linarith
  have sub (s) (hs : s ∈ Icc a b) : (x, s) ∈ O ∧ 0 < q s := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have l : t - r / 2 ≤ s := hs.1
    have u : s ≤ t + r / 2 := hs.2
    constructor <;> linarith
  have tube : ({x} : Set X) ×ˢ Icc a b ⊆ O := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    change y = x at hy
    subst y
    exact (sub s hs).1
  obtain ⟨W, V, hw, _, hxw, hiv, hO⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho tube
  have ab := (ha.trans hb').le
  have neg : p (x, a) < 0 := (eq a).trans_lt
    (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub a ⟨le_rfl, ab⟩).2)
  have pos : 0 < p (x, b) := (eq b).symm ▸
    mul_pos (sub_pos.mpr hb') (sub b ⟨ab, le_rfl⟩).2
  refine ⟨W ∩ ({y | p (y, a) < 0} ∩ {y | 0 < p (y, b)}),
    hw.inter ((isOpen_lt (p.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const).inter (isOpen_lt continuous_const
      (p.continuous.comp (continuous_id.prodMk continuous_const)))),
    ⟨hxw (mem_singleton _), neg, pos⟩, ?_⟩
  rintro y ⟨hy, hya, hyb⟩
  have c : Continuous (fun s => p (y, s)) := p.continuous.comp (continuous_const.prodMk continuous_id)
  have hm : (0 : ℝ) ∈ (fun s => p (y, s)) '' Icc a b :=
    intermediate_value_Icc ab c.continuousOn
      ⟨(show p (y, a) < 0 from hya).le, (show 0 < p (y, b) from hyb).le⟩
  obtain ⟨s, hs, he⟩ := hm
  exact ⟨s, hO ⟨hy, hiv hs⟩, hp _ he⟩

/-- If the marked heights are complete on the dense stratum, then all
marked heights on its closure occur as limits, even at a multiple root
when another test vanishes simply there. -/
theorem limiting_heights_of_crossings {G : Set (X × ℝ)} (hc : IsClosed G)
    (hg : SimpleVerticalZeros G) {U : Set X} (hd : Dense U)
    {k : ℕ} (θ : Fin k → X → ℝ)
    (all_marks : ∀ x ∈ U, ∀ t, (x, t) ∈ G ↔ ∃ i, θ i x = t) (x : X) :
    limitingHeights U θ x = {t | (x, t) ∈ G} := by
  ext t
  constructor
  · intro ht
    have sub : (⋃ i, (fun y => (y, θ i y)) '' U) ⊆ G := by
      intro z hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hz
      exact (all_marks y hy _).mpr ⟨i, rfl⟩
    exact closure_minimal sub hc ht
  · intro ht
    apply mem_closure_iff.mpr
    intro O ho hx
    obtain ⟨W, hw, hxw, hW⟩ := nearby_vertical_zeros hg ht ho hx
    obtain ⟨y, hy, hyu⟩ := mem_closure_iff.mp (hd x) W hw hxw
    obtain ⟨s, hO, hs⟩ := hW y hy
    obtain ⟨i, rfl⟩ := (all_marks y hyu s).mp hs
    exact ⟨_, hO, mem_iUnion.mpr ⟨i, y, hyu, rfl⟩⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.nearby_vertical_zeros
#print axioms KingDimcaExperiment.limiting_heights_of_crossings
