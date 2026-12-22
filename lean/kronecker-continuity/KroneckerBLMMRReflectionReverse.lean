import Mathlib

/-!
# Reflection of a row with a binomial factor

Reflection is taken at a prescribed degree bound. The factor `(1+X)^k`
is fixed by reflection at k, even when the other factor has degree
strictly below its bound.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Mutation
open Polynomial

private theorem pad_degree (k : ℕ) : ((1+X : Polynomial ℤ)^k).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero]

private theorem reflect_binomial (k : ℕ) :
    Polynomial.reflect k ((1+X : Polynomial ℤ)^k) = (1+X)^k := by
  ext i
  rw [coeff_reflect, coeff_one_add_X_pow, coeff_one_add_X_pow]
  by_cases hi : i ≤ k
  · rw [revAt_le hi, Nat.choose_symm hi]
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi)]

theorem reverse_pad {m r p : ℕ} (hp : p ≤ r) (F : Polynomial ℤ) (hf : F.natDegree ≤ m*p) :
    Polynomial.reflect (m*r) ((1+X)^(m*(r-p)) * F) =
      (1+X)^(m*(r-p)) * Polynomial.reflect (m*p) F := by
  have he : m*r = m*(r-p) + m*p := by rw [← Nat.mul_add, Nat.sub_add_cancel hp]
  rw [he, reflect_mul _ _ (pad_degree (m*(r-p))) hf, reflect_binomial]

theorem reverse_coeff {n q : ℕ} {F : Polynomial ℤ} (hf : F.natDegree ≤ n) :
    (Polynomial.reflect n F).coeff q = if q ≤ n then F.coeff (n-q) else 0 := by
  rw [coeff_reflect]
  by_cases h : q ≤ n
  · rw [revAt_le h, ite_eq_left h]
  · have hq : n < q := lt_of_not_ge h
    rw [revAt_eq_self_of_lt hq, ite_eq_right h, coeff_eq_zero_of_natDegree_lt (hf.trans_lt hq)]

def trunc (b : ℕ) (f : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (b+1), Polynomial.monomial i (f i)

theorem coeff_trunc (b : ℕ) (f : ℕ → ℤ) (q : ℕ) :
    (trunc b f).coeff q = if q ≤ b then f q else 0 := by
  rw [trunc, finsetSum_coeff]
  by_cases h : q ≤ b
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
    · exact coeff_monomial_same q (f q)
    · intro i _ hi
      exact coeff_monomial_of_ne (f i) (Ne.symm hi)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact coeff_monomial_of_ne (f i) (by omega)

theorem natDegree_trunc (b : ℕ) (f : ℕ → ℤ) : (trunc b f).natDegree ≤ b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro q hq
  rw [coeff_trunc, ite_eq_right (not_le.mpr hq)]

end BLMMRPrimitive.Mutation
end
