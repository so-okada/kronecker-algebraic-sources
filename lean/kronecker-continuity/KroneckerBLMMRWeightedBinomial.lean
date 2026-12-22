import Mathlib

/-!
# A weighted binomial convolution

Marking one of the chosen elements from the second block reduces
Vandermonde's identity by one in both degree and block size. The
calculation uses no division and includes degrees above the total size.
-/

set_option autoImplicit false
namespace BLMMRPrimitive

private theorem choose_convolution (a b q : ℕ) :
    (∑ j ∈ Finset.range (q+1), a.choose j * b.choose (q-j)) = (a+b).choose q := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem marked_succ (a b n : ℕ) :
    (∑ j ∈ Finset.range (n+1+1),
      a.choose j * ((b+1).choose (n+1-j) * (n+1-j))) =
      (b+1) * (a+b).choose n := by
  rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, mul_zero, add_zero,
    ← choose_convolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : n+1-j = n-j+1 := by omega
  rw [he, ← Nat.add_one_mul_choose_eq, mul_left_comm]

private theorem marked_choose (m k q : ℕ) :
    (k+1) * (∑ j ∈ Finset.range (q+1),
      (k*m).choose j * (m.choose (q-j) * (q-j))) =
      ((k+1)*m).choose q * q := by
  cases m with
  | zero =>
    have hz (n : ℕ) : Nat.choose 0 n * n = 0 := by cases n <;> simp
    simp only [mul_zero, hz, Finset.sum_const_zero]
  | succ m =>
    cases q with
    | zero => simp
    | succ n =>
      have he : (k+1)*(m+1) = k*(m+1)+m+1 := by ring
      rw [marked_succ, ← mul_assoc, he, Nat.add_one_mul_choose_eq]

theorem weighted_binomial (m k s q : ℕ) :
    (∑ j ∈ Finset.range (q+1), (((k*m).choose j : ℕ) : ℤ) *
      ((m : ℤ) * ((s : ℤ) - ((k : ℤ)+1) * ((q-j : ℕ) : ℤ)) *
        ((m.choose (q-j) : ℕ) : ℤ))) =
    (m : ℤ) * ((s : ℤ) - (q : ℤ)) * ((((k+1)*m).choose q : ℕ) : ℤ) := by
  have h₀ := congrArg (fun n : ℕ => (n : ℤ)) (choose_convolution (k*m) m q)
  have h₁ := congrArg (fun n : ℕ => (n : ℤ)) (marked_choose m k q)
  rw [show k*m+m = (k+1)*m by ring] at h₀
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₀ h₁
  calc
    _ = (m : ℤ) * s * (∑ j ∈ Finset.range (q+1),
          ((k*m).choose j : ℤ) * (m.choose (q-j) : ℤ)) -
        (m : ℤ) * (((k : ℤ)+1) * (∑ j ∈ Finset.range (q+1),
          ((k*m).choose j : ℤ) * ((m.choose (q-j) : ℤ) * ((q-j : ℕ) : ℤ)))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [h₀, h₁]; ring

end BLMMRPrimitive
