import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! The four boundary evaluations of the eliminant. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
namespace Boundary
open Polynomial

variable {R : Type} [CommRing R]

def left (m : ℕ) (q x : R) := C (x*q) * (X - C (-1))^m
def right (m : ℕ) (q b : R) := C b * (X - C (-q))^m
def low (k : ℕ) (a : R) := C a * X^k

def factor (m : ℕ) (q : R) := ((-1)^m*((1-q)^m*q))^m

theorem degree_left (m : ℕ) (q x : R) : (left m q x).natDegree ≤ m := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  exact (Nat.mul_le_mul_left m (natDegree_X_sub_C_le _)).trans (by simp)
theorem degree_right (m : ℕ) (q b : R) : (right m q b).natDegree ≤ m := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  exact (Nat.mul_le_mul_left m (natDegree_X_sub_C_le _)).trans (by simp)
theorem degree_low (k : ℕ) (a : R) : (low k a).natDegree ≤ k := by
  exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

theorem low_resultant (m k : ℕ) (h : k ≤ m) (c : R) (g : Polynomial R)
    (hg : g.natDegree ≤ m) :
    resultant (low k c) g m m =
      c^m * ((-1)^(m*(m-k)) * g.coeff m ^ (m-k) * g.coeff 0 ^ k) := by
  unfold low
  rw [resultant_C_mul_left]
  have H := resultant_add_left_deg (X^k) g k m (m-k) (natDegree_X_pow_le _)
  rw [Nat.add_sub_of_le h, resultant_X_pow_left g k m hg] at H
  rw [H]

theorem low_invariant (m k j : ℕ) (hk : k ≤ m) (hj : 0 < j) (hjm : j < m)
    (a c : R) (g : Polynomial R) (hg : g.natDegree ≤ m) :
    resultant (low k a) (g+low j c) m m = resultant (low k a) g m m := by
  have hl := (degree_low j c).trans_lt hjm
  have h0 : (low j c).coeff 0 = 0 := by
    simp [low,coeff_zero_eq_eval_zero,zero_pow hj.ne']
  rw [low_resultant m k hk a _ ((natDegree_add_le _ _).trans (max_le hg hl.le)),
    low_resultant m k hk a _ hg, coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt hl,
    h0,add_zero,add_zero]

theorem x_axis (d : ℕ) (q b x : R) :
    resultant (left (d+1) q x + low 1 (-((1-q)^(d+1))))
      (right (d+1) q b) (d+1) (d+1) =
      factor (d+1) q * (1+x)^(d+1) * b^(d+1) := by
  have hf := (natDegree_add_le _ _).trans (max_le (degree_left (d+1) q x)
    ((degree_low 1 (-((1-q)^(d+1)))).trans (by omega)))
  unfold right
  rw [resultant_C_mul_right, resultant_X_sub_C_pow_right _ _ _ _ hf]
  have e : eval (-q) (left (d+1) q x + low 1 (-((1-q)^(d+1)))) =
      (1-q)^(d+1)*q*(1+x) := by
    simp only [left, low,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X,pow_one]
    rw [show -q - -1 = 1-q by ring]
    ring
  rw [e, factor, pow_mul]
  simp only [mul_pow]
  ring

theorem p_axis (d : ℕ) (q b x p : R) :
    resultant (left (d+1) q x)
      (right (d+1) q b + low d (-((1-q)^(d+1))*p)) (d+1) (d+1) =
      factor (d+1) q * x^(d+1) * (b+p)^(d+1) := by
  have hg := (natDegree_add_le _ _).trans (max_le (degree_right (d+1) q b)
    ((degree_low d (-((1-q)^(d+1))*p)).trans (by omega)))
  unfold left
  rw [resultant_C_mul_left, resultant_X_sub_C_pow_left _ _ _ _ hg]
  have e : eval (-1) (right (d+1) q b + low d (-((1-q)^(d+1))*p)) =
      (-1)^(d+1) * (1-q)^(d+1) * (b+p) := by
    simp only [right, low,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
    rw [show (-1:R) - -q = -1*(1-q) by ring, mul_pow,pow_succ (-1:R) d]
    ring
  rw [e, factor]
  simp only [mul_pow]
  ring

theorem common_root {m : ℕ} (hm : 0 < m) (f g : Polynomial R)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m)
    (r : R) (h₁ : eval r f = 0) (h₂ : eval r g = 0) :
    resultant f g m m = 0 := by
  obtain ⟨a,b,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (.inl hm.ne')
  simpa [h₁,h₂] using (congrArg (eval r) h).symm

end Boundary
end WeistAdjacent
