import CrossingStack
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Marks obtained from derivatives

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Polynomial

variable {X : Type} [TopologicalSpace X]

/-- The last vanishing member of the derivative chain has a simple root. -/
theorem last_vanishing_derivative {n : ℕ} (p : ℕ → Polynomial ℝ) (t : ℝ)
    (step : ∀ i < n, derivative (p i) = p (i + 1))
    (top : (p n).eval t ≠ 0) (hit : ∃ i < n, (p i).eval t = 0) :
    ∃ i < n, ∃ q : Polynomial ℝ, q.eval t ≠ 0 ∧ p i = (Polynomial.X - Polynomial.C t) * q := by
  let S := (Finset.range n).filter fun i => (p i).eval t = 0
  have hn : S.Nonempty := by
    obtain ⟨i, hi, hz⟩ := hit
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hz⟩⟩
  let i := S.max' hn
  obtain ⟨hi, hz⟩ := Finset.mem_filter.mp (show i ∈ S from S.max'_mem hn)
  have h := Finset.mem_range.mp hi
  have hnext : (p (i + 1)).eval t ≠ 0 := by
    intro hzero
    rcases (show i + 1 ≤ n from h).eq_or_lt with e | e
    · exact top (e ▸ hzero)
    · have hm : i + 1 ≤ i := Finset.le_max' S _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr e, hzero⟩)
      omega
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (p i) t from hz)
  refine ⟨i, h, q, ?_, hq⟩
  rw [← step i h, hq, derivative_mul] at hnext
  simpa using hnext

def derivativeMarks (n : ℕ) (p : ℕ → X → Polynomial ℝ) : Set (X × ℝ) :=
  {z | ∃ i < n, (p i z.1).eval z.2 = 0}

theorem derivative_marks_closed {n : ℕ} (p : ℕ → X → Polynomial ℝ)
    (cp : ∀ i < n, Continuous (fun z : X × ℝ => (p i z.1).eval z.2)) :
    IsClosed (derivativeMarks n p) := by
  have eq : derivativeMarks n p =
      ⋃ i : Fin n, {z : X × ℝ | (p i.val z.1).eval z.2 = 0} := by
    ext z
    constructor
    · rintro ⟨i, hi, hz⟩
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hz⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨i.val, i.isLt, hi⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (cp i.val i.isLt) continuous_const

/-- Including all derivative roots supplies a crossing even at an
even-multiplicity root of the original polynomial. -/
theorem derivative_marks_cross {n : ℕ} (p : ℕ → X → Polynomial ℝ)
    (cp : ∀ i < n, Continuous (fun z : X × ℝ => (p i z.1).eval z.2))
    (step : ∀ i < n, ∀ x, derivative (p i x) = p (i + 1) x)
    (top : ∀ x t, (p n x).eval t ≠ 0) :
    SimpleVerticalZeros (derivativeMarks n p) := by
  intro x t h
  obtain ⟨i, hi, q, hq, eq⟩ := last_vanishing_derivative (fun j => p j x) t
    (fun j hj => step j hj x) (top x t) h
  let f : C(X × ℝ, ℝ) := ⟨fun z => (p i z.1).eval z.2, cp i hi⟩
  let g : C(ℝ, ℝ) := ⟨fun s => q.eval s, q.continuous⟩
  have val (s : ℝ) : f (x, s) = (s - t) * g s := by
    change (p i x).eval s = (s - t) * q.eval s
    rw [eq, eval_mul, eval_sub, eval_X, eval_C]
  rcases lt_or_gt_of_ne hq with hn | hp
  · refine ⟨-f, fun z hz => ⟨i, hi, neg_eq_zero.mp (show -f z = 0 from hz)⟩,
      -g, neg_pos.mpr hn, ?_⟩
    intro s
    change -f (x, s) = (s - t) * -g s
    rw [val, mul_neg]
  · exact ⟨f, fun z hz => ⟨i, hi, hz⟩, g, hp, val⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.last_vanishing_derivative
#print axioms KingDimcaExperiment.derivative_marks_closed
#print axioms KingDimcaExperiment.derivative_marks_cross
