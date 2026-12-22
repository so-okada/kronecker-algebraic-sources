import KroneckerBLMMRErase
import KroneckerBLMMRTranspose

/-!
# The two free-edge counts

For a fixed horizontal grade q, group all compatible gradings according
to the grading obtained by erasing free vertical grades. On each fiber
the factor from free edges is the same polynomial. Transposition then
supplies the other convolution with the same left hand side.
-/

noncomputable section
set_option autoImplicit false

namespace BLMMRPrimitive
open KroneckerWeights KroneckerDyck KroneckerSourceGradingDictionary
open scoped Classical BigOperators

namespace Erasure
variable {m N : ℕ}

private def term (shape : ℕ → Bool) (P : Grades m N → Prop) (d : Grades m N) :
    Polynomial ℕ :=
  if P d then (weight d : Polynomial ℕ) * Polynomial.X ^ vsum shape d else 0

private def enumPoly (shape : ℕ → Bool) (P : Grades m N → Prop) : Polynomial ℕ :=
  ∑ d : Grades m N, term shape P d

private theorem coeff_enum (shape : ℕ → Bool) (P : Grades m N → Prop) (p : ℕ) :
    (enumPoly shape P).coeff p = weightedCount (fun d => P d ∧ vsum shape d = p) := by
  rw [enumPoly, Polynomial.finsetSum_coeff, weightedCount]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : P d
  · by_cases hk : p = vsum shape d
    · simp [term, h, hk, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
    · simp [term, h, hk, Ne.symm hk, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
  · simp [term, h]

private theorem one_fiber (shape : ℕ → Bool) (q k : ℕ)
    (count : ∀ d : Grades m N, good shape q d → (freeSet shape d).card = k)
    (c : Grades m N) :
    (∑ d : Grades m N, if erase shape d = c then term shape (good shape q) d else 0) =
      (1 + Polynomial.X) ^ (m * k) *
        term shape (fun d => good shape q d ∧ fixedGrades shape d) c := by
  by_cases h : good shape q c ∧ fixedGrades shape c
  · have hc := count c h.1
    calc
      _ = (∑ d : Grades m N, if eraseGrades (freeSet shape c) d = c then
            (weight d : Polynomial ℕ) *
              Polynomial.X ^ (∑ i ∈ freeSet shape c, (d i).val) else 0) *
            Polynomial.X ^ vsum shape c := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        by_cases he : erase shape d = c
        · have he' := (fiber_iff shape d c).mp he
          have hg := (good_erase shape q d).mp (he.symm ▸ h.1)
          have hf : freeSet shape d = freeSet shape c := by
            rw [← he, free_erase]
          have hv := vertical_split shape d
          rw [he, hf] at hv
          simp only [ite_eq_left he, ite_eq_left he', term, ite_eq_left hg]
          rw [hv, Nat.add_comm (vsum shape c), pow_add, mul_assoc]
        · have he' := mt (fiber_iff shape d c).mpr he
          simp only [ite_eq_right he, ite_eq_right he', zero_mul]
      _ = _ := by
        rw [fill_poly _ _ h.2, hc, term, ite_eq_left h]
        ac_rfl
  · have hz : term shape (fun d => good shape q d ∧ fixedGrades shape d) c = 0 := by
      rw [term, ite_eq_right h]
    rw [hz, mul_zero]
    apply Finset.sum_eq_zero
    intro d _
    by_cases he : erase shape d = c
    · have hn : ¬ good shape q d := by
        intro hg
        apply h
        rw [← he]
        exact ⟨(good_erase shape q d).mpr hg, fixed_erase shape d⟩
      simp only [ite_eq_left he, term, ite_eq_right hn]
    · exact ite_eq_right he

/-- In this identity k is the number of free vertical positions. -/
private theorem polynomial_decomposition (shape : ℕ → Bool) (q k : ℕ)
    (count : ∀ d : Grades m N, good shape q d → (freeSet shape d).card = k) :
    enumPoly shape (good (m := m) (N := N) shape q) =
      (1 + Polynomial.X) ^ (m * k) *
        enumPoly shape (fun d : Grades m N => good shape q d ∧ fixedGrades shape d) := by
  calc
    _ = ∑ d : Grades m N, ∑ c : Grades m N,
          if erase shape d = c then term shape (good shape q) d else 0 := by
      simp [enumPoly]
    _ = ∑ c : Grades m N, ∑ d : Grades m N,
          if erase shape d = c then term shape (good shape q) d else 0 := Finset.sum_comm
    _ = _ := by
      rw [enumPoly, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact one_fiber shape q k count c

private theorem coeff_total (m r s q p : ℕ) :
    (enumPoly (pathShape r s) (good (m := m) (N := r+s) (pathShape r s) q)).coeff p =
      totalCount m r s p q := by
  rw [coeff_enum, totalCount]
  apply congrArg (weightedCount (m := m) (n := r+s))
  funext d
  apply propext
  simp only [good, hsum, vsum, compatibleGrades, and_assoc]

private theorem coeff_supported (m r s q p : ℕ) :
    (enumPoly (pathShape r s)
      (fun d : Grades m (r+s) => good (pathShape r s) q d ∧
        fixedGrades (pathShape r s) d)).coeff p = directPlus m r s p q := by
  rw [coeff_enum, directPlus]
  apply congrArg (weightedCount (m := m) (n := r+s))
  funext d
  exact propext (tight_iff _ _ _ d).symm

theorem total_convolution (m r s p q : ℕ) (hr : 0 < r) (hs : 0 < s) (hq : q ≤ s) :
    totalCount m r s p q = ∑ i ∈ Finset.range (p+1),
      (m * (s-q)).choose i * directPlus m r s (p-i) q := by
  have h := polynomial_decomposition (m := m) (N := r+s) (pathShape r s) q (s-q)
    (fun d hg => freeSet_card hr hs hq d hg.2)
  rw [← coeff_total, h, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.coeff_one_add_X_pow, Nat.cast_id, coeff_supported]

end Erasure

/-- Both convolutions count the same compatible gradings, without a
determinant condition. The weak inequalities include both boundaries. -/
theorem two_convolutions (m r s p q : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hp : p ≤ r) (hq : q ≤ s) :
    (∑ i ∈ Finset.range (p+1), (m * (s-q)).choose i * directPlus m r s (p-i) q) =
      ∑ j ∈ Finset.range (q+1), (m * (r-p)).choose j * directMinus m r s p (q-j) := by
  unfold directMinus
  rw [← Erasure.total_convolution m r s p q hr hs hq,
    ← Erasure.total_convolution m s r q p hs hr hp, totalCount_swap m r s p q hr hs]

end BLMMRPrimitive
end
