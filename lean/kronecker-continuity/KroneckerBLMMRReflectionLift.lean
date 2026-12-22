import Mathlib
import KroneckerBLMMRReflectionRow

/-!
# Lifting the reflected rows

Subtract the terms already determined in lower rows. The residual is
divisible by the frame power of the new row, and its degree is at most
`m * r`. Factoring off the frame power leaves a row of degree at most
`m * p` over the integers.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive
open Polynomial

private def liftTerm (m r s p i : ℕ) (F : Polynomial ℤ) : Polynomial ℤ :=
  ((m * s).choose (p - i) : ℤ) • ((1 + X) ^ (m * (r - i)) * F)

private def liftTarget (m r p : ℕ) (N : ℕ → Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (p + 1), rowShift m (p - i) ((1 + X) ^ (m * (r - i)) * N i)

private theorem framed_degree {m r i : ℕ} {F : Polynomial ℤ}
    (hi : i ≤ r) (hF : F.natDegree ≤ m * i) :
    ((1 + X) ^ (m * (r - i)) * F).natDegree ≤ m * r := by
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_one_add, natDegree_X, mul_one]
  have he : m * (r - i) + m * i = m * r := by rw [← Nat.mul_add, Nat.sub_add_cancel hi]
  omega

private theorem quotient_degree {m r p : ℕ} {F : Polynomial ℤ} (hp : p ≤ r)
    (h : ((1 + X) ^ (m * (r - p)) * F).natDegree ≤ m * r) :
    F.natDegree ≤ m * p := by
  by_cases hz : F = 0
  · simp [hz]
  have hn : (1 + X : Polynomial ℤ) ≠ 0 := by
    intro he
    have := congrArg Polynomial.natDegree he
    simp at this
  rw [natDegree_mul (pow_ne_zero _ hn) hz, natDegree_pow, natDegree_one_add,
    natDegree_X, mul_one] at h
  have he : m * (r - p) + m * p = m * r := by rw [← Nat.mul_add, Nat.sub_add_cancel hp]
  omega

private theorem lift_one_row {m r s p : ℕ} (hp : p ≤ r)
    (N E : ℕ → Polynomial ℤ) (hN : ∀ i ≤ p, (N i).natDegree ≤ m * i)
    (hE : ∀ i < p, (E i).natDegree ≤ m * i) :
    ∃ F : Polynomial ℤ, F.natDegree ≤ m * p ∧
      (∑ i ∈ Finset.range p, liftTerm m r s p i (E i)) +
        (1 + X) ^ (m * (r - p)) * F = liftTarget m r p N := by
  let A := ∑ i ∈ Finset.range p, liftTerm m r s p i (E i)
  have ha : (1 + X) ^ (m * (r - p)) ∣ A := by
    unfold A
    apply Finset.dvd_sum
    intro i hi
    have hip := Finset.mem_range.mp hi
    unfold liftTerm
    rw [← mul_smul_comm]
    have hle := Nat.mul_le_mul_left m (show r - p ≤ r - i by omega)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _
  have hb : (1 + X) ^ (m * (r - p)) ∣ liftTarget m r p N := by
    unfold liftTarget
    apply Finset.dvd_sum
    intro i hi
    exact rowShift_dvd_frame m r i p (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp (N i)
  have da : A.natDegree ≤ m * r := by
    unfold A
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hip := Finset.mem_range.mp hi
    unfold liftTerm
    exact (natDegree_smul_le _ _).trans (framed_degree (hip.le.trans hp) (hE i hip))
  have db : (liftTarget m r p N).natDegree ≤ m * r := by
    unfold liftTarget
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hip := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hd := framed_degree (hip.trans hp) (hN i hip)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro q hq
    rw [coeff_rowShift, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hq), mul_zero]
  obtain ⟨F, he⟩ := dvd_sub hb ha
  refine ⟨F, quotient_degree hp ?_, ?_⟩
  · rw [← he]
    exact (natDegree_sub_le_iff_left da).mpr db
  · change A + _ = _
    rw [← he, add_comm, sub_add_cancel]

theorem lifted_rows {m r s a : ℕ} (ha : a ≤ r) (N : ℕ → Polynomial ℤ)
    (hN : ∀ p ≤ a, (N p).natDegree ≤ m * p) :
    ∃ E : ℕ → Polynomial ℤ, (∀ p ≤ a, (E p).natDegree ≤ m * p) ∧
      ∀ p ≤ a, (∑ i ∈ Finset.range (p + 1),
        (((m * s).choose (p - i) : ℕ) : ℤ) • ((1 + X) ^ (m * (r - i)) * E i)) =
        ∑ i ∈ Finset.range (p + 1), rowShift m (p - i) ((1 + X) ^ (m * (r - i)) * N i) := by
  have aux (n : ℕ) (hn : n ≤ a + 1) :
      ∃ E : ℕ → Polynomial ℤ, (∀ p < n, (E p).natDegree ≤ m * p) ∧
        ∀ p < n, (∑ i ∈ Finset.range (p + 1), liftTerm m r s p i (E i)) =
          liftTarget m r p N := by
    induction n with
    | zero => exact ⟨fun _ => 0, by simp, by simp⟩
    | succ p ih =>
      obtain ⟨E, hE, hrows⟩ := ih (by omega)
      obtain ⟨F, hF, he⟩ := lift_one_row (m := m) (s := s) (p := p) (r := r) (by omega) N E
        (fun i hi => hN i (by omega)) hE
      let E' (i : ℕ) := if i = p then F else E i
      have prev (t q : ℕ) (hq : q ≤ p) :
          (∑ i ∈ Finset.range q, liftTerm m r s t i (E' i)) =
            ∑ i ∈ Finset.range q, liftTerm m r s t i (E i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hip := (Finset.mem_range.mp hi).trans_le hq
        rw [show E' i = E i from ite_eq_right hip.ne]
      refine ⟨E', ?_, ?_⟩
      · intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
        · rw [show E' i = E i from ite_eq_right hl.ne]
          exact hE i hl
        · simpa [E'] using hF
      · intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
        · exact (prev i (i + 1) hl).trans (hrows i hl)
        · rw [Finset.sum_range_succ, prev _ _ le_rfl]
          simpa [E', liftTerm] using he
  obtain ⟨E, hE, he⟩ := aux (a + 1) le_rfl
  exact ⟨E, fun p hp => hE p (Nat.lt_succ_of_le hp), fun p hp => he p (Nat.lt_succ_of_le hp)⟩

end BLMMRPrimitive
end
