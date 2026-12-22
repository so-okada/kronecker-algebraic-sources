import Mathlib

/-!
# Divisibility of rows under the binomial transform

The coefficient of x^d after substituting y(1+x)^m for y is a diagonal
operator on polynomials in y. At each step of the Vandermonde expansion,
losing a factor of 1+y costs at least one unit of x-degree.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open Polynomial

def rowShift (m d : ℕ) (F : Polynomial ℤ) : Polynomial ℤ :=
  ∑ q ∈ F.support, C (((m*q).choose d : ℤ) * F.coeff q) * X^q

theorem coeff_rowShift (m d : ℕ) (F : Polynomial ℤ) (q : ℕ) :
    (rowShift m d F).coeff q = ((m*q).choose d : ℤ) * F.coeff q := by
  rw [rowShift, finsetSum_coeff, Finset.sum_eq_single q]
  · rw [coeff_C_mul, coeff_X_pow]
    simp
  · intro i _ hi
    rw [coeff_C_mul, coeff_X_pow]
    simp [Ne.symm hi]
  · intro hq
    have hz : F.coeff q = 0 := by simpa [mem_support_iff] using hq
    simp [hz]

private theorem choose_step (m d q : ℕ) (z : ℤ) :
    ((m*(q+1)).choose d : ℤ) * z =
      ((m*q).choose d : ℤ) * z +
      ∑ k ∈ Finset.range d, (m.choose (k+1) : ℤ) *
        (((m*q).choose (d-(k+1)) : ℤ) * z) := by
  rw [Nat.mul_succ, Nat.add_comm (m*q) m, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    Nat.add_comm, Nat.cast_add, add_mul]
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.cast_sum, Nat.cast_mul,
    Finset.sum_mul, mul_assoc]

private theorem rowShift_step (m d : ℕ) (F : Polynomial ℤ) :
    rowShift m d ((1+X)*F) =
      (1+X)*rowShift m d F +
        X * ∑ k ∈ Finset.range d,
          (m.choose (k+1) : Polynomial ℤ) * rowShift m (d-(k+1)) F := by
  rw [add_mul, one_mul, add_mul, one_mul]
  ext q
  cases q with
  | zero => simp [coeff_rowShift]
  | succ q =>
    simp only [coeff_rowShift, coeff_add, coeff_X_mul, finsetSum_coeff, coeff_natCast_mul]
    rw [mul_add, choose_step m d q (F.coeff q), add_assoc]

theorem rowShift_dvd (m d e : ℕ) (F : Polynomial ℤ) :
    (1+X)^(e-d) ∣ rowShift m d ((1+X)^e * F) := by
  induction e generalizing d with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, rowShift_step]
    apply dvd_add
    · refine (pow_dvd_pow _ (show e+1-d ≤ e-d+1 by omega)).trans ?_
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih d)
    · apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro k hk
      apply dvd_mul_of_dvd_right
      have hk' := Finset.mem_range.mp hk
      exact (pow_dvd_pow _ (show e+1-d ≤ e-(d-(k+1)) by omega)).trans (ih _)

theorem rowShift_dvd_frame (m r i p : ℕ) (hi : i ≤ p) (hp : p ≤ r)
    (F : Polynomial ℤ) :
    (1+X)^(m*(r-p)) ∣ rowShift m (p-i) ((1+X)^(m*(r-i)) * F) := by
  by_cases hm : m = 0
  · simp [hm]
  have hmul : p-i ≤ m*(p-i) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (p-i) (show 1 ≤ m by omega)
  have he : m*(r-p) + m*(p-i) = m*(r-i) := by
    rw [← Nat.mul_add, show r-p+(p-i) = r-i by omega]
  exact (pow_dvd_pow _ (show m*(r-p) ≤ m*(r-i)-(p-i) by omega)).trans
    (rowShift_dvd m (p-i) (m*(r-i)) F)

end BLMMRPrimitive
end
