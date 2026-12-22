import KroneckerBLMMRSupport
import Mathlib

/-!
# Independent choices of the erased grades

Each edge has m colors. Erasing an arbitrary set of edges does not change
the weights on its complement. The polynomial tracks the sum of the grades
placed back on the erased edges, including the case of an empty set.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive
open KroneckerWeights
open scoped BigOperators

variable {m N : ℕ}

def eraseGrades (S : Finset (Fin N)) (d : Grades m N) : Grades m N :=
  fun i => if i ∈ S then 0 else d i

private def fillFactor (S : Finset (Fin N)) (c : Grades m N)
    (i : Fin N) (k : Fin (m+1)) : Polynomial ℕ :=
  if i ∈ S then (m.choose k.val : Polynomial ℕ) * Polynomial.X ^ k.val
  else if k = c i then (m.choose (c i).val : Polynomial ℕ) else 0

private theorem weighted_product (S : Finset (Fin N)) (d : Grades m N)
    (P : Polynomial ℕ) (f : Fin N → ℕ) :
    (∏ i : Fin N, (m.choose (d i).val : Polynomial ℕ) * P ^ (if i ∈ S then f i else 0)) =
      (weight d : Polynomial ℕ) * P ^ (∑ i ∈ S, f i) := by
  have hs : (∑ i : Fin N, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
    rw [hf]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs, weight, Nat.cast_prod]

private theorem fill_product (S : Finset (Fin N)) (c d : Grades m N)
    (hz : ∀ i ∈ S, c i = 0) :
    (∏ i : Fin N, fillFactor S c i (d i)) =
      if eraseGrades S d = c then
        (weight d : Polynomial ℕ) * Polynomial.X ^ (∑ i ∈ S, (d i).val)
      else 0 := by
  by_cases he : eraseGrades S d = c
  · rw [ite_eq_left he, ← weighted_product S d Polynomial.X (fun i => (d i).val)]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [fillFactor, ite_eq_left hi]
    · have hd : d i = c i := by simpa only [eraseGrades, ite_eq_right hi] using congrFun he i
      simp [fillFactor, hi, hd]
  · rw [ite_eq_right he]
    have hex : ¬ ∀ i, eraseGrades S d i = c i := fun h => he (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hex
    have hn : i ∉ S := by
      intro hs
      exact hi (by simp only [eraseGrades, ite_eq_left hs, hz i hs])
    have hd : d i ≠ c i := by simpa only [eraseGrades, ite_eq_right hn] using hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fillFactor, hn, hd])

private theorem fill_sum (S : Finset (Fin N)) (c : Grades m N)
    (hz : ∀ i ∈ S, c i = 0) (i : Fin N) :
    (∑ k : Fin (m+1), fillFactor S c i k) =
      (m.choose (c i).val : Polynomial ℕ) *
        (1 + Polynomial.X) ^ (if i ∈ S then m else 0) := by
  by_cases hi : i ∈ S
  · simp only [fillFactor, ite_eq_left hi, hz i hi, Fin.val_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (m.choose k : Polynomial ℕ) * Polynomial.X ^ k) (m+1),
      add_comm (1 : Polynomial ℕ), add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, mul_comm]
  · simp [fillFactor, hi]

/-- The generating polynomial for all fillings of a fixed erased grading. -/
theorem fill_poly (S : Finset (Fin N)) (c : Grades m N)
    (hz : ∀ i ∈ S, c i = 0) :
    (∑ d : Grades m N, if eraseGrades S d = c then
      (weight d : Polynomial ℕ) * Polynomial.X ^ (∑ i ∈ S, (d i).val) else 0) =
      (weight c : Polynomial ℕ) * (1 + Polynomial.X) ^ (m * S.card) := by
  calc
    _ = ∑ d : Grades m N, ∏ i : Fin N, fillFactor S c i (d i) := by
      apply Finset.sum_congr rfl
      intro d _
      exact (fill_product S c d hz).symm
    _ = ∏ i : Fin N, ∑ k : Fin (m+1), fillFactor S c i k :=
      (Fintype.prod_sum (fun i (k : Fin (m+1)) => fillFactor S c i k)).symm
    _ = (weight c : Polynomial ℕ) * (1 + Polynomial.X) ^ (∑ _i ∈ S, m) := by
      simp_rw [fill_sum S c hz]
      exact weighted_product S c (1 + Polynomial.X) (fun _ => m)
    _ = _ := by simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm S.card m]

end BLMMRPrimitive
end
