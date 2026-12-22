import KroneckerBLMMRErase

/-!
# Vanishing beyond the vertical grade bound

A tight grading has horizontal total b and vertical total a. The s−b
free vertical edges have grade zero, so at most b vertical edges can
contribute to a. Each has grade at most m.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open Erasure KroneckerWeights KroneckerDyck KroneckerColoring
open KroneckerSourceGradingDictionary KroneckerSourcePartitions
open scoped BigOperators

variable {m a b r s : ℕ}

private theorem vertical_count_nat (hr : 0 < r) (hs : 0 < s) :
    (∑ i : Fin (r+s), if pathShape r s i.val then 0 else 1 : ℕ) = s := by
  have he : ((∑ i : Fin (r+s), if pathShape r s i.val then 0 else 1 : ℕ) : ℤ) =
      (s : ℤ) := by
    rw [Nat.cast_sum, ← (path_dimensions hr hs).2, VEdges]
    apply Finset.sum_congr rfl
    intro i _
    cases pathShape r s i.val <;> simp
  exact_mod_cast he

/-- Charging each free edge its full capacity bounds the remaining grades. -/
theorem sourceTight_bound (hr : 0 < r) (hs : 0 < s) (hb : b ≤ s)
    {d : Grades m (r+s)} (ht : SourceTight (pathShape r s) a b d) : a ≤ m*b := by
  obtain ⟨⟨hg, hf⟩, hv⟩ := (tight_iff (pathShape r s) a b d).mp ht
  have he : m * (freeSet (pathShape r s) d).card =
      ∑ i : Fin (r+s), if i ∈ freeSet (pathShape r s) d then m else 0 := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  have hbound : vsum (pathShape r s) d + m * (freeSet (pathShape r s) d).card ≤ m*s := by
    rw [he]
    calc
      _ ≤ ∑ i : Fin (r+s), m * (if pathShape r s i.val then 0 else 1) := by
        unfold vsum vTotal
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ freeSet (pathShape r s) d
        · have hshape := ((mem_free (pathShape r s) d i).mp hi).1
          simp [vTerm, hi, hshape, hf i hi]
        · cases hshape : pathShape r s i.val with
          | false => simpa [vTerm, hi, hshape] using Nat.le_of_lt_succ (d i).isLt
          | true => simp [vTerm, hi, hshape]
      _ = m*s := by rw [← Finset.mul_sum, vertical_count_nat hr hs]
  rw [hv, freeSet_card hr hs hb d hg.2] at hbound
  have heq : m*s = m*b + m*(s-b) := by rw [← Nat.mul_add, Nat.add_sub_of_le hb]
  rw [heq] at hbound
  omega

theorem directPlus_outside (hr : 0 < r) (hs : 0 < s) (hb : b ≤ s) (hout : m*b < a) :
    directPlus m r s a b = 0 := by
  classical
  unfold directPlus weightedCount
  apply Finset.sum_eq_zero
  intro d _
  exact ite_eq_right (fun ht => (not_le_of_gt hout) (sourceTight_bound hr hs hb (d := d) ht))

theorem coefficient_outside {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hout : m*b < a) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = 0 := by
  obtain ⟨r, s, hr, hs, hd⟩ := strict_frame ha hb hc
  rw [counting_linear hm ha hb hc hr.le hs.le hd,
    directPlus_outside (ha.trans hr) (hb.trans hs) hs.le hout, Nat.cast_zero]

end BLMMRPrimitive
