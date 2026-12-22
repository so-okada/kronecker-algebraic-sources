import KroneckerReinekeBipartitePack
/-! Multiplicities for a square Kronecker representation. A strict
increase at one vertex costs more than the entire positive weight. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Expansion
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open Reineke.Bipartite
attribute [local instance] Classical.decEq

variable (D : Datum)
def margin := (∑ v, (D.weight v).toNat * D.dimension v) + 1
def left (v : D.V) := margin D + (D.weight v).toNat
def right (v : D.V) := margin D + (-D.weight v).toNat

theorem left_pos (v : D.V) : 0 < left D v := by unfold left margin; omega
theorem right_pos (v : D.V) : 0 < right D v := by unfold right margin; omega
theorem diff (v : D.V) : (left D v : ℤ) - right D v = D.weight v := by
  unfold left right
  omega

abbrev Copies (c : D.V → ℕ) := Σ v, Fin (c v)
def dims (c : D.V → ℕ) (i : Copies D c) := D.dimension i.1
def amount (c x : D.V → ℕ) := ∑ v, c v * x v
abbrev L := dims D (left D)
abbrev R := dims D (right D)

theorem total_eq (c : D.V → ℕ) : total (dims D c) = amount D c D.dimension := by
  unfold total amount
  rw [Fintype.sum_sigma]
  simp [dims]

theorem gap (x : D.V → ℕ) :
    (amount D (left D) x : ℤ) - amount D (right D) x =
      ∑ v, D.weight v * (x v : ℤ) := by
  simp only [amount,Nat.cast_sum,Nat.cast_mul,← Finset.sum_sub_distrib,← sub_mul,diff]

theorem square (hb : Balanced D) : total (L D) = total (R D) := by
  rw [total_eq,total_eq]
  exact_mod_cast sub_eq_zero.mp ((gap D D.dimension).trans hb)

theorem positive (hz : Nonzero D) : 0 < total (L D) := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hz
  rw [total_eq]
  exact lt_of_lt_of_le (Nat.mul_pos (left_pos D v) (Nat.pos_of_ne_zero hv))
    (Finset.single_le_sum (f := fun i => left D i * D.dimension i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

theorem loss (x y : D.V → ℕ) (hle : x ≤ y) (hd : x ≤ D.dimension) (hne : x ≠ y) :
    amount D (left D) x < amount D (right D) y := by
  have hl : amount D (left D) x ≤ margin D * (∑ v, x v) + (margin D - 1) := by
    simp only [amount,left,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    apply Nat.add_le_add_left
    rw [margin,Nat.add_sub_cancel]
    exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hd v)
  have hr : margin D * (∑ v, y v) ≤ amount D (right D) y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hne
  have lt : (∑ v, x v) < ∑ v, y v :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨v,Finset.mem_univ _,lt_of_le_of_ne (hle v) hv⟩
  have hm := Nat.mul_le_mul_left (margin D) lt
  rw [Nat.mul_succ] at hm
  have hp : 0 < margin D := Nat.succ_pos _
  omega

end Reineke.Expansion
