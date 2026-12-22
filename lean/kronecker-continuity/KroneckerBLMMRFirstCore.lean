import KroneckerBLMMRPrimitive

/-!
# The primitive coefficient in dimension (2,3)

The frame (3,4) has determinant one. Its coefficient rectangle has
twelve entries, so only binomial coefficients through degree three occur.
We verify all twelve equations over the rationals and apply uniqueness.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence
open scoped BigOperators

namespace FirstCore

private theorem choose_two (n : ℕ) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h : ((n : ℚ) + 1) * n = ((n+1).choose 2 : ℚ) * 2 := by
      have he := Nat.add_one_mul_choose_eq n 1
      rw [Nat.choose_one_right] at he
      exact_mod_cast he
    push_cast
    linarith only [h]

private theorem choose_three (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h : ((n : ℚ) + 1) * (n.choose 2 : ℚ) = ((n+1).choose 3 : ℚ) * 3 := by
      exact_mod_cast Nat.add_one_mul_choose_eq n 2
    rw [choose_two] at h
    push_cast
    linarith only [h]

private def table (x : ℚ) : Table ℚ
  | 0, 0 => (1, 1)
  | 0, 1 => (3*x, 0)
  | 0, 2 => (3*x*(3*x-1)/2, 0)
  | 0, 3 => (x*(3*x-2)*(3*x-1)/2, 0)
  | 1, 0 => (0, 4*x)
  | 1, 1 => (0, x^2)
  | 1, 2 => (x^2*(x-1), 0)
  | 1, 3 => (x^2*(x-1)*(17*x-10)/6, 0)
  | 2, 0 => (0, 2*x*(4*x-1))
  | 2, 1 => (0, x^2*(11*x-5)/2)
  | 2, 2 => (0, x^2*(x-1)*(3*x-1)/2)
  | 2, 3 => (x^2*(x-1)*(3*x^2-5*x+1)/6, 0)
  | _, _ => (0, 0)

private def rational (K : Kernel ℤ) : Kernel ℚ := fun p q i => (K p q i : ℚ)

private theorem sum_two (f : ℕ → ℚ) :
    (∑ i ∈ Finset.range 2, f i) = f 0 + f 1 := by
  rw [show (2 : ℕ) = 1+1 from rfl, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]

private theorem sum_three (f : ℕ → ℚ) :
    (∑ i ∈ Finset.range 3, f i) = f 0 + f 1 + f 2 := by
  rw [show (3 : ℕ) = 2+1 from rfl, Finset.sum_range_succ, sum_two]

set_option maxHeartbeats 800000 in
private theorem solution (m : ℕ) :
    Solution 2 3 3 4 (rational (binLeft m 4)) (rational (binRight m 3)) (table m) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro p q hp hq
    interval_cases p <;> interval_cases q <;>
      norm_num [leftTail, rightTail, sum_two, sum_three, rational, binLeft, binRight,
        choose_two, choose_three, table] <;> ring
  · intro p q hp hq hn hd
    interval_cases p <;> interval_cases q <;> first | rfl | (exfalso; revert hn hd; decide)
  · intro p q hp hq hn hd
    interval_cases p <;> interval_cases q <;> first | rfl | (exfalso; revert hn hd; decide)

theorem computed_formula (m : ℕ) :
    (computed m 2 3 3 4 : ℚ) =
      (m : ℚ)^2 * ((m : ℚ)-1) * (3*(m : ℚ)^2 - 5*m + 1) / 6 := by
  have hd : delta 3 4 2 3 = 1 := by decide
  have hs := solve_spec 2 3 3 4 (binLeft m 4) (binRight m 3)
    (fun _ _ hp _ hn => no_tie (a := 2) (r := 3) (by decide) (by decide) hd hp hn)
  exact congrArg Prod.fst (Recurrence.unique (hs.map (Int.castRingHom ℚ))
    (solution m) 2 3 le_rfl le_rfl)

end FirstCore

theorem coefficient_first_core {m : ℕ} (hm : 3 ≤ m) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m 2 3) =
      (m : ℚ)^2 * ((m : ℚ)-1) * (3*(m : ℚ)^2 - 5*m + 1) / 6 := by
  rw [coefficient_eq_computed (a := 2) (b := 3) (r := 3) (s := 4)
    hm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact FirstCore.computed_formula m

/-- Normalization for comparison with the Euler number in dimension (2,3). -/
def firstCore (m : ℕ) : ℚ :=
  (m : ℚ) * ((m : ℚ)-1) * (3*(m : ℚ)^2 - 5*m + 1) / 6

theorem coefficient_first_core_normalized {m : ℕ} (hm : 3 ≤ m) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m 2 3) = (m : ℚ) * firstCore m := by
  rw [coefficient_first_core hm, firstCore]
  ring

end BLMMRPrimitive
