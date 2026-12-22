import Mathlib

/-!
# The single-label convolution in Lemma 6 of the flag proof notes linked from ../BLMMR-PRIMITIVE.md

The processing order is decreasing. An initially occupied smallest label
shifts the parameter to c+1. If the smallest label is absent, it is added
last and contributes c-h, where h is the number of higher final labels.
The latter coefficient can be negative, so the sums take values in ℤ.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

/-- Equation (15) multiplied by k!, with zero outside the summation range. -/
def labelSum (c h k : ℕ) : ℤ :=
  if k ≤ h then (h.factorial : ℤ) * (c.choose (h-k) : ℤ) else 0

theorem labelSum_above {c h k : ℕ} (hk : h < k) : labelSum c h k = 0 := by
  exact ite_eq_right (not_le.mpr hk)

theorem labelSum_diag (c h : ℕ) : labelSum c h h = (h.factorial : ℤ) := by
  simp [labelSum]

theorem labelSum_zero (c k : ℕ) : labelSum c 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [labelSum]

/-- The identity is signed. Casting before subtracting handles h-k > c. -/
private theorem choose_step (c h k : ℕ) (hk : k ≤ h) :
    ((h : ℤ) + 1) * (c.choose (h-k+1) : ℤ) =
      (k : ℤ) * ((c+1).choose (h-k+1) : ℤ) + ((c : ℤ) - h) * (c.choose (h-k) : ℤ) := by
  have he := congrArg (fun n : ℕ => (n : ℤ)) (Nat.add_one_mul_choose_eq c (h-k))
  simp only [Nat.choose_succ_succ', Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hk] at he ⊢
  linear_combination -he

/-- The weighted form of (14). The multiplier k removes the first term at k=0. -/
theorem labelSum_succ (c h k : ℕ) :
    labelSum c (h+1) k = (k : ℤ) * labelSum (c+1) h (k-1) +
      ((c : ℤ) - h) * labelSum c h k := by
  by_cases hk : k ≤ h
  · have hp : (k : ℤ) * labelSum (c+1) h (k-1) =
        (k : ℤ) * ((h.factorial : ℤ) * ((c+1).choose (h-k+1) : ℤ)) := by
      by_cases hz : k = 0
      · simp [hz]
      · have ht : k-1 ≤ h := by omega
        have he : h-(k-1) = h-k+1 := by omega
        rw [labelSum, ite_eq_left ht, he]
    have hl : k ≤ h+1 := by omega
    have hi : h+1-k = h-k+1 := by omega
    rw [hp]
    unfold labelSum
    rw [ite_eq_left hl, ite_eq_left hk, hi, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    linear_combination (h.factorial : ℤ) * choose_step c h k hk
  · by_cases he : k = h+1
    · subst k
      rw [labelSum_diag, Nat.add_sub_cancel, labelSum_diag,
        labelSum_above (Nat.lt_succ_self h), Nat.factorial_succ, Nat.cast_mul]
      ring
    · have h₁ : h+1 < k := by omega
      have h₂ : h < k-1 := by omega
      have h₃ : h < k := by omega
      rw [labelSum_above h₁, labelSum_above h₂, labelSum_above h₃, mul_zero,
        mul_zero, add_zero]

/-- Equation (14) before weighting by the initial k! choices. -/
def traversal : ℕ → ℕ → ℕ → ℤ
  | 0, _, k => if k = 0 then 1 else 0
  | h+1, c, k => (if k = 0 then 0 else traversal h (c+1) (k-1)) +
      ((c : ℤ) - h) * traversal h c k

/-- Division-free version of (15), including out-of-range k. -/
theorem traversal_weighted (c h k : ℕ) :
    (k.factorial : ℤ) * traversal h c k = labelSum c h k := by
  induction h generalizing c k with
  | zero => cases k <;> simp [traversal, labelSum_zero]
  | succ h ih =>
    rw [traversal, labelSum_succ, ← ih (c+1) (k-1), ← ih c k]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.factorial_succ,
        Nat.cast_mul]
      ring

/-- Acting on initial weights k! f(k), the resulting coefficient at h labels. -/
def radial (c h : ℕ) (f : ℕ → ℤ) : ℤ :=
  (h.factorial : ℤ) * ∑ i ∈ Finset.range (h+1), (c.choose i : ℤ) * f (h-i)

theorem radial_zero (c : ℕ) (f : ℕ → ℤ) : radial c 0 f = f 0 := by
  simp [radial]

theorem radial_eq (c h : ℕ) (f : ℕ → ℤ) :
    radial c h f = ∑ k ∈ Finset.range (h+1), labelSum c h k * f k := by
  unfold radial
  rw [← Finset.sum_range_reflect (fun k => labelSum c h k * f k) (h+1),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : h-(h-i) = i := by omega
  rw [Nat.add_sub_cancel, labelSum, ite_eq_left (Nat.sub_le h i), he, mul_assoc]

/-- Summing over initial sizes gives the binomial convolution. -/
theorem radial_eq_traversal (c h : ℕ) (f : ℕ → ℤ) :
    radial c h f = ∑ k ∈ Finset.range (h+1),
      traversal h c k * ((k.factorial : ℤ) * f k) := by
  rw [radial_eq]
  apply Finset.sum_congr rfl
  intro k _
  rw [← traversal_weighted]
  ring

/-- Split the convolution according to the occupancy of the smallest label.
On the occupied branch the initial weight (k+1)! f(k+1) is written as
k! times the shifted function to which the induction hypothesis applies. -/
theorem radial_succ (c h : ℕ) (f : ℕ → ℤ) :
    radial c (h+1) f =
      radial (c+1) h (fun k => ((k : ℤ) + 1) * f (k+1)) +
      ((c : ℤ) - h) * radial c h f := by
  rw [radial_eq, radial_eq, radial_eq]
  calc
    _ = (∑ k ∈ Finset.range (h+1+1), (k : ℤ) * labelSum (c+1) h (k-1) * f k) +
        ∑ k ∈ Finset.range (h+1+1), ((c : ℤ) - h) * labelSum c h k * f k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [labelSum_succ, add_mul]
    _ = _ := by
      refine congrArg₂ (fun a b : ℤ => a + b) ?_ ?_
      · rw [Finset.sum_range_succ' _ (h+1)]
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_add,
          Nat.cast_one]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · rw [Finset.sum_range_succ _ (h+1), labelSum_above (Nat.lt_succ_self h),
          mul_zero, zero_mul, add_zero, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        exact mul_assoc _ _ _

end BLMMRPrimitive.Flags
