import KroneckerBLMMRPrimitive
import KroneckerBLMMRWeightedBinomial

/-!
# The primitive coefficient for a one-dimensional source

Use the frame (2a+1,2). On the row q=0 the positive array is supported
only at the origin. On the row q=1 its entry at p is m(r−2p) times
the binomial coefficient of p in (1+x)^m.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence
open scoped BigOperators

namespace OneSource

private def rows (m r : ℕ) : Table ℤ := fun p q =>
  if q = 0 then (if p = 0 then 1 else 0, ((2*m).choose p : ℤ))
  else ((m : ℤ) * ((r : ℤ) - 2 * p) * (m.choose p : ℤ), 0)

private theorem full_left (m p q : ℕ) (D : Table ℤ) :
    (D p q).1 + leftTail (binLeft m 2) D p q =
      ∑ i ∈ Finset.range (p+1), ((m*(2-q)).choose i : ℤ) * (D (p-i) q).1 := by
  rw [Finset.sum_range_succ']
  simp only [leftTail, binLeft, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  exact add_comm _ _

private theorem row_zero (m r p : ℕ) :
    (rows m r p 0).1 + leftTail (binLeft m 2) (rows m r) p 0 =
      (rows m r p 0).2 + rightTail (binRight m r) (rows m r) p 0 := by
  rw [full_left, Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_self p))]
  · rw [Nat.sub_zero, Nat.mul_comm m 2]
    simp [rows, rightTail]
  · intro i hi hip
    have h := Finset.mem_range.mp hi
    have hn : p-i ≠ 0 := by omega
    change ((m*(2-0)).choose i : ℤ) * (if p-i = 0 then 1 else 0) = 0
    rw [ite_eq_right hn, mul_zero]

private theorem row_one (m r p : ℕ) (hp : p ≤ r) :
    (rows m r p 1).1 + leftTail (binLeft m 2) (rows m r) p 1 =
      (rows m r p 1).2 + rightTail (binRight m r) (rows m r) p 1 := by
  have hm : m*(2-1) = m := Nat.mul_one m
  rw [full_left, hm, rightTail, Finset.range_one, Finset.sum_singleton]
  change (∑ i ∈ Finset.range (p+1), (m.choose i : ℤ) *
      ((m : ℤ) * ((r : ℤ) - 2 * ((p-i : ℕ) : ℤ)) * (m.choose (p-i) : ℤ))) =
    0 + ((m*(r-p)).choose 1 : ℤ) * ((2*m).choose p : ℤ)
  rw [zero_add, Nat.choose_one_right, Nat.cast_mul, Nat.cast_sub hp]
  simpa only [one_mul, show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num,
    show (1 : ℕ) + 1 = 2 by decide] using weighted_binomial m 1 r p

private theorem solution (m a : ℕ) :
    Solution a 1 (2*a+1) 2 (binLeft m 2) (binRight m (2*a+1)) (rows m (2*a+1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rows]
  · intro p q hp hq
    interval_cases q
    · exact row_zero m (2*a+1) p
    · exact row_one m (2*a+1) p (by omega)
  · intro p q hp hq hn hd
    interval_cases q
    · have hp₀ : p ≠ 0 := by omega
      simp [rows, hp₀]
    · norm_num [delta] at hd
      omega
  · intro p q hp hq hn hd
    interval_cases q
    · norm_num [delta] at hd
      omega
    · simp [rows]

theorem determinant (a : ℕ) : delta (2*a+1) 2 a 1 = 1 := by
  unfold delta
  push_cast
  ring

end OneSource

theorem computed_one_source (m : ℕ) {a : ℕ} (ha : 0 < a) :
    computed m a 1 (2*a+1) 2 = (m : ℤ) * (m.choose a : ℤ) := by
  have hr : a < 2*a+1 := by omega
  have spec := solve_spec a 1 (2*a+1) 2 (binLeft m 2) (binRight m (2*a+1))
    (fun _ _ hp _ hn => no_tie ha hr (OneSource.determinant a) hp hn)
  have he : computed m a 1 (2*a+1) 2 = (OneSource.rows m (2*a+1) a 1).1 :=
    congrArg Prod.fst (Recurrence.unique spec (OneSource.solution m a) a 1 le_rfl le_rfl)
  rw [he]
  change (m : ℤ) * (((2*a+1 : ℕ) : ℤ) - 2 * a) * (m.choose a : ℤ) = _
  rw [show ((2*a+1 : ℕ) : ℤ) - 2 * a = 1 by omega, mul_one]

theorem coefficient_one_source {m a : ℕ} (hm : 3 ≤ m) (ha : 0 < a) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a 1) = (m : ℚ) * (m.choose a : ℚ) := by
  have hr : a < 2*a+1 := by omega
  rw [coefficient_eq_computed hm ha (by decide : 0 < 1) (by simp) hr
    (by decide : 1 < 2) (OneSource.determinant a), computed_one_source m ha]
  simp

end BLMMRPrimitive
