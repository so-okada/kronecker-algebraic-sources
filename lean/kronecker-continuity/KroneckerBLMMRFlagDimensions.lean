import KroneckerBLMMRFlagLift

/-!
# Counting free matrix entries for the flag Euler form

For the filtered map S → T, a column i can have a nonzero entry in
row j only on the same arm and at a jump no later than i. The m arrow
blocks have no triangular restriction. No disjointness is needed for
the dimension count.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

def allowed (S T : Finset Label) : Finset (Label × Label) :=
  (S ×ˢ T).filter (fun ij => ij.1.1 = ij.2.1 ∧ ij.2.2 ≤ ij.1.2)

private theorem filtered_sum (S T : Finset Label) :
    (∑ i ∈ S, ∑ j ∈ T, if i.1 = j.1 ∧ j.2 ≤ i.2 then (1 : ℤ) else 0) =
      ((allowed S T).card : ℤ) := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  simp [allowed]

private theorem arrow_sum (m : ℕ) (S T : Finset Label) :
    (∑ i ∈ S, ∑ j ∈ T, if i.1 = true ∧ j.1 = false then (m : ℤ) else 0) =
      (m : ℤ) * size true S * size false T := by
  have hp : (S ×ˢ T).filter (fun ij => ij.1.1 = true ∧ ij.2.1 = false) =
      (part true S ×ˢ part false T) := by
    ext ij
    simp only [Finset.mem_filter, Finset.mem_product, part]
    tauto
  rw [← Finset.sum_product', ← Finset.sum_filter, hp]
  simp [Finset.card_product, size]
  ring

/-- The filtered change-of-splitting dimension minus the unrestricted
off-diagonal arrow-block dimension. -/
theorem form_eq_card (m r s : ℕ) (S T : Finset Label) :
    (kronecker m r s).B S T =
      ((allowed S T).card : ℤ) - (m : ℤ) * size true S * size false T := by
  rw [← filtered_sum S T, ← arrow_sum m S T, ← Finset.sum_sub_distrib]
  unfold Form.B
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hi : i.1 <;> cases hj : j.1 <;> simp [kronecker, hi, hj]

end BLMMRPrimitive.Flags
