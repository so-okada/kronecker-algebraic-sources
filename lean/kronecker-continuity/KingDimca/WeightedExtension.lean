import ExceptionalEmbedding

/-!
# Weighted extensions

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Metric
variable {X : Type} [MetricSpace X] {A : Set X} {f : X → ℝ}

def weightedDistance (A : Set X) (f : X → ℝ) (x : X) : ℝ :=
  ⨅ a : A, f a.val * dist x a.val

def UnitBounds (A : Set X) (f : X → ℝ) : Prop :=
  ∀ a ∈ A, f a ∈ Icc (1 : ℝ) 2

theorem weighted_le (hb : UnitBounds A f) (x : X) {a : X} (ha : a ∈ A) :
    weightedDistance A f x ≤ f a * dist x a := by
  have h : BddBelow (range (fun z : A => f z.val * dist x z.val)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact mul_nonneg (zero_le_one.trans (hb _ z.property).1) dist_nonneg
  exact ciInf_le h (⟨a, ha⟩ : A)

theorem le_weighted (hn : A.Nonempty) {x : X} {c : ℝ}
    (h : ∀ a ∈ A, c ≤ f a * dist x a) : c ≤ weightedDistance A f x := by
  let : Nonempty A := hn.to_subtype
  exact le_ciInf fun a => h _ a.property

theorem le_multiple_infDist (hn : A.Nonempty) {x : X} {b c : ℝ} (hc : 0 < c)
    (h : ∀ a ∈ A, b ≤ c * dist x a) : b ≤ c * infDist x A := by
  let : Nonempty A := hn.to_subtype
  rw [mul_comm, ← div_le_iff₀ hc, infDist_eq_iInf]
  exact le_ciInf fun a => (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact h _ a.property)

theorem weighted_bounds (hn : A.Nonempty) (hb : UnitBounds A f) (x : X) :
    infDist x A ≤ weightedDistance A f x ∧ weightedDistance A f x ≤ 2 * infDist x A := by
  constructor
  · apply le_weighted hn
    intro a ha
    exact (infDist_le_dist_of_mem ha).trans (le_mul_of_one_le_left dist_nonneg (hb a ha).1)
  · apply le_multiple_infDist hn (by norm_num)
    intro a ha
    exact (weighted_le hb x ha).trans (mul_le_mul_of_nonneg_right (hb a ha).2 dist_nonneg)

theorem weighted_variation (hn : A.Nonempty) (hb : UnitBounds A f) (x y : X) :
    weightedDistance A f x - 2 * dist x y ≤ weightedDistance A f y := by
  apply le_weighted hn
  intro a ha
  have h := mul_le_mul_of_nonneg_left (dist_triangle x y a)
    (zero_le_one.trans (hb a ha).1)
  linarith [weighted_le hb x ha, mul_le_mul_of_nonneg_right (hb a ha).2 (dist_nonneg (x := x) (y := y))]

theorem continuous_weightedDistance (hn : A.Nonempty) (hb : UnitBounds A f) :
    Continuous (weightedDistance A f) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro y hy
  have h := weighted_variation hn hb x y
  have h' := weighted_variation hn hb y x
  rw [dist_comm] at h'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_comm y x]

open scoped Classical in
def extendBounded (A : Set X) (f : X → ℝ) (x : X) : ℝ :=
  if x ∈ A then f x else if A.Nonempty then weightedDistance A f x / infDist x A else 1

theorem extendBounded_eq : EqOn (extendBounded A f) f A := by
  intro x hx
  simp [extendBounded, hx]

theorem extendBounded_bounds {S : Set X} (hb : UnitBounds A f)
    (hc : S ∩ closure A ⊆ A) : UnitBounds S (extendBounded A f) := by
  intro x hx
  by_cases ha : x ∈ A
  · rw [extendBounded_eq ha]
    exact hb x ha
  by_cases hn : A.Nonempty
  · have hd := (infDist_pos_iff_notMem_closure hn).mp (show x ∉ closure A from
      fun h => ha (hc ⟨hx, h⟩))
    obtain ⟨h₁, h₂⟩ := weighted_bounds hn hb x
    simp only [extendBounded, ha, hn, ↓reduceIte, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd,
      one_mul]
    exact ⟨h₁, h₂⟩
  · norm_num [extendBounded, ha, hn]

#print axioms KingDimcaExperiment.weighted_bounds
#print axioms KingDimcaExperiment.continuous_weightedDistance
#print axioms KingDimcaExperiment.extendBounded_eq
#print axioms KingDimcaExperiment.extendBounded_bounds

theorem extendBounded_near (hb : UnitBounds A f) {x y : X} (hx : x ∈ A)
    (hy : y ∉ closure A) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : ∀ a ∈ A, dist a x < δ → dist (f a) (f x) < ε)
    (hd : dist y x < δ / 3) :
    dist (extendBounded A f y) (f x) ≤ ε := by
  have hn : A.Nonempty := ⟨x, hx⟩
  have hp := (infDist_pos_iff_notMem_closure hn).mp hy
  have hle : infDist y A ≤ dist y x := infDist_le_dist_of_mem hx
  have hfar (a : X) (ha : ¬ dist a x < δ) : 2 * infDist y A ≤ dist y a := by
    linarith [dist_triangle a y x, dist_comm a y]
  have hclose (a : X) (ha : a ∈ A) (h : dist a x < δ) :
      -ε < f a - f x ∧ f a - f x < ε := by
    simpa only [Real.dist_eq, abs_lt] using hδ a ha h
  have hlow : (f x - ε) * infDist y A ≤ weightedDistance A f y := by
    apply le_weighted hn
    intro a ha
    by_cases h : dist a x < δ
    · exact (mul_le_mul_of_nonneg_right (show f x - ε ≤ f a by linarith [(hclose a ha h).1])
        hp.le).trans (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem ha)
        (zero_le_one.trans (hb a ha).1))
    · exact (mul_le_mul_of_nonneg_right (show f x - ε ≤ 2 by linarith [(hb x hx).2])
        hp.le).trans ((hfar a h).trans (le_mul_of_one_le_left dist_nonneg (hb a ha).1))
  have hhigh : weightedDistance A f y ≤ (f x + ε) * infDist y A := by
    apply le_multiple_infDist hn (by linarith [(hb x hx).1])
    intro a ha
    by_cases h : dist a x < δ
    · exact (weighted_le hb y ha).trans (mul_le_mul_of_nonneg_right
        (by linarith [(hclose a ha h).2]) dist_nonneg)
    · exact (weighted_bounds hn hb y).2.trans ((hfar a h).trans
        (le_mul_of_one_le_left dist_nonneg (by linarith [(hb x hx).1])))
  have ha : y ∉ A := fun h => hy (subset_closure h)
  simp only [extendBounded, ha, hn, ↓reduceIte, Real.dist_eq, abs_le]
  constructor <;> linarith [(le_div_iff₀ hp).mpr hlow, (div_le_iff₀ hp).mpr hhigh]

theorem continuousOn_extendBounded {S : Set X} (hb : UnitBounds A f)
    (hc : S ∩ closure A ⊆ A) (hf : ContinuousOn f A) :
    ContinuousOn (extendBounded A f) S := by
  intro x hx
  by_cases ha : x ∈ A
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hd, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf x ha) (ε/2) (by positivity)
    refine ⟨δ/3, by positivity, ?_⟩
    intro y hy hyx
    rw [extendBounded_eq ha]
    by_cases hm : y ∈ A
    · rw [extendBounded_eq hm]
      exact (hδ hm (by linarith)).trans (by linarith)
    · exact (extendBounded_near hb ha (fun h => hm (hc ⟨hy, h⟩))
        (half_pos hε) (fun _ hz => hδ hz) hyx).trans_lt (by linarith)
  · have hxc : x ∉ closure A := fun h => ha (hc ⟨hx, h⟩)
    by_cases hn : A.Nonempty
    · have hp := (infDist_pos_iff_notMem_closure hn).mp hxc
      have hcont := (continuous_weightedDistance hn hb).continuousAt.div
        (continuous_infDist_pt A).continuousAt hp.ne'
      apply ContinuousAt.continuousWithinAt
      apply hcont.congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      have hya : y ∉ A := fun h => hy (subset_closure h)
      simp [extendBounded, hya, hn]
    · rw [not_nonempty_iff_eq_empty.mp hn]
      rw [show extendBounded ∅ f = fun _ => (1 : ℝ) by funext z; simp [extendBounded]]
      exact continuousWithinAt_const

end KingDimcaExperiment
#print axioms KingDimcaExperiment.extendBounded_near
#print axioms KingDimcaExperiment.continuousOn_extendBounded
