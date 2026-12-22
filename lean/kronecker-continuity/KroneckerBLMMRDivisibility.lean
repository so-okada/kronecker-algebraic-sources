import KroneckerBLMMRPrimitive

/-!
# Integrality before the geometric comparison

Each individual weight of a tight grading in positive coprime
dimensions is divisible by m. Mark one chosen colour on an edge.
Both total grades times the weight are then divisible by m. The
determinant-one identity removes the two totals.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerColoring KroneckerWeights KroneckerDyck
open KroneckerSourceGradingDictionary KroneckerSourceGradeBounds
open scoped BigOperators

variable {m N a b : ℕ}

private theorem mark_colour (m k : ℕ) : m ∣ k * m.choose k := by
  cases k with
  | zero => simp
  | succ k =>
    cases m with
    | zero => simp
    | succ m =>
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _

theorem mark_edge (d : Grades m N) (i : Fin N) : m ∣ (d i).val * weight d := by
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ (fun j => m.choose (d j).val) (Finset.mem_univ i),
    ← mul_assoc]
  exact dvd_mul_of_dvd_left (mark_colour _ _) _

theorem weight_dvd (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {shape : ℕ → Bool} {d : Grades m N} (h : SourceTight shape a b d) :
    m ∣ weight d := by
  have hmark (i : Fin N) : (m : ℤ) ∣ ((d i).val : ℤ) * (weight d : ℤ) := by
    exact_mod_cast mark_edge d i
  have h₁ : (m : ℤ) ∣ (b : ℤ) * (weight d : ℤ) := by
    rw [← h.2.1, horizontal_formula, Finset.sum_mul]
    apply Finset.dvd_sum
    intro i _
    unfold hPart
    split
    · exact hmark i
    · simp
  have h₂ : (m : ℤ) ∣ (a : ℤ) * (weight d : ℤ) := by
    rw [← h.2.2.1, vertical_formula, Finset.sum_mul]
    apply Finset.dvd_sum
    intro i _
    unfold vPart
    split
    · simp
    · exact hmark i
  obtain ⟨r,s,_,_,hd⟩ := strict_frame ha hb hc
  have hw : (m : ℤ) ∣ (weight d : ℤ) := by
    have he := dvd_sub (dvd_mul_of_dvd_right h₁ (r : ℤ)) (dvd_mul_of_dvd_right h₂ (s : ℤ))
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, hd, one_mul] at he
    exact he
  exact_mod_cast hw

theorem directPlus_dvd (m r s : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    m ∣ directPlus m r s a b := by
  classical
  unfold directPlus weightedCount
  apply Finset.dvd_sum
  intro d _
  split
  · rename_i ht
    exact weight_dvd ha hb hc ht
  · exact dvd_zero _

theorem coefficient_multiple (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ n : ℕ, PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (n : ℚ) := by
  obtain ⟨r,s,hr,hs,hd⟩ := strict_frame ha hb hc
  obtain ⟨n,hn⟩ := directPlus_dvd m r s ha hb hc
  exact ⟨n, by rw [counting_linear hm ha hb hc hr.le hs.le hd, hn, Nat.cast_mul]⟩

end BLMMRPrimitive
end
