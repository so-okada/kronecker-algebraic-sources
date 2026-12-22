import KroneckerBLMMRNormRange

/-!
# Two topological calculations for three arrows and norm at least −15

Verify the small coefficient table in the kernel. The final equivalence
separates these coefficient computations from the two Euler values.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence

namespace ThreeArrows

private def table : Table ℤ
  | 0, 0 => (1, 1)
  | 0, 1 => (12, 0)
  | 0, 2 => (66, 0)
  | 0, 3 => (220, 0)
  | 0, 4 => (495, 0)
  | 1, 0 => (0, 15)
  | 1, 1 => (0, 9)
  | 1, 2 => (27, 0)
  | 1, 3 => (264, 0)
  | 1, 4 => (1161, 0)
  | 2, 0 => (0, 105)
  | 2, 1 => (0, 162)
  | 2, 2 => (0, 72)
  | 2, 3 => (78, 0)
  | 2, 4 => (927, 0)
  | 3, 0 => (0, 455)
  | 3, 1 => (0, 1275)
  | 3, 2 => (0, 1326)
  | 3, 3 => (0, 570)
  | 3, 4 => (204, 0)
  | _, _ => (0, 0)

set_option maxHeartbeats 1800000 in
private theorem solution : Solution 3 4 4 5 (binLeft 3 5) (binRight 3 4) table := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro p q hp hq
    interval_cases p <;> interval_cases q <;> decide
  · intro p q hp hq
    interval_cases p <;> interval_cases q <;> decide
  · intro p q hp hq
    interval_cases p <;> interval_cases q <;> decide

theorem coefficient_three_four :
    PowerSeries.coeff 1 (BLMMR410.witness.wall 3 3 4) = 204 := by
  have hd : delta 4 5 3 4 = 1 := by decide
  have hs := solve_spec 3 4 4 5 (binLeft 3 5) (binRight 3 4)
    (fun _ _ hp _ hn => no_tie (a := 3) (r := 4) (by decide) (by decide) hd hp hn)
  have he : computed 3 3 4 4 5 = 204 :=
    congrArg Prod.fst (Recurrence.unique hs solution 3 4 le_rfl le_rfl)
  rw [coefficient_eq_computed (m := 3) (a := 3) (b := 4) (r := 4) (s := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd, he]
  norm_num

set_option maxHeartbeats 900000 in
theorem small_cases : normCases 3 10 = {(2,3),(3,4)} := by
  ext ⟨a,b⟩
  rw [mem_normCases (by decide)]
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb,_,hd,hq⟩
    have hl : a ≤ 3 := by
      by_contra! h
      have hp : 0 ≤ (b : ℤ)-a := by omega
      have ht : 0 ≤ 2*(a : ℤ)-b := by omega
      have hn : 0 ≤ (a : ℤ)-4 := by omega
      have hm : 0 ≤ (a : ℤ)+4 := by omega
      unfold normValue at hq
      norm_num at hq
      linarith only [hq,mul_nonneg hp ht,mul_nonneg hn hm]
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

private theorem first_iff : ExactAt 3 2 3 ↔ topEuler 3 2 3 = 13 := by
  rw [ExactAt,coefficient_first_core (m := 3) (by decide)]
  norm_num
  constructor
  · intro h
    have he : (topEuler 3 2 3 : ℚ) = 13 := by linarith
    exact_mod_cast he
  · intro h
    rw [h]
    norm_num

private theorem second_iff : ExactAt 3 3 4 ↔ topEuler 3 3 4 = 68 := by
  rw [ExactAt,coefficient_three_four]
  norm_num
  constructor
  · intro h
    have he : (topEuler 3 3 4 : ℚ) = 68 := by linarith
    exact_mod_cast he
  · intro h
    rw [h]
    norm_num

theorem through_fifteen :
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → -15 ≤ normValue 3 a b → ExactAt 3 a b) ↔
      topEuler 3 2 3 = 13 ∧ topEuler 3 3 4 = 68 := by
  have h := finite_norm_criterion (m := 3) (by decide) 10
  rw [small_cases] at h
  have hlast : (∀ p ∈ ({(3,4)} : Finset (ℕ × ℕ)), ExactAt 3 p.1 p.2) ↔ ExactAt 3 3 4 := by
    simp
  simpa only [show (13 - 6*((3 : ℕ) : ℤ) - ((10 : ℕ) : ℤ)) = -15 by decide,
    Finset.forall_mem_insert,hlast,first_iff,second_iff] using h

end ThreeArrows
end BLMMRPrimitive
