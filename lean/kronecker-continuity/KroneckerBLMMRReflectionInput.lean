import KroneckerBLMMRReflectionBalance
import KroneckerBLMMRReflectionSupport
import KroneckerBLMMRReflectionFrame

/-!
# Constructing triangular rows from the finite recurrence

The negative array has row degree at most mp. Extend each row by
zero beyond b and use the polynomial lift. The low coefficients of
the padded output coincide with the positive array by cancellation.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Mutation
open Polynomial Recurrence

variable {m r s a b : ℕ} {D : Table ℤ} {E N : Rows}

def negativeRows (b : ℕ) (D : Table ℤ) : Rows :=
  fun p => trunc b (fun q => (D p q).2)

theorem negative_coeff (b : ℕ) (D : Table ℤ) (p q : ℕ) :
    (negativeRows b D p).coeff q = if q ≤ b then (D p q).2 else 0 :=
  coeff_trunc _ _ _

theorem negative_support (h : Solution a b r s (binLeft m s) (binRight m r) D)
    (p : ℕ) (hp : p ≤ a) (q : ℕ) (hn : p+q ≠ 0) (hd : 0 ≤ delta r s p q) :
    (negativeRows b D p).coeff q = 0 := by
  rw [negative_coeff]
  split
  · rename_i hq
    exact h.minus p q hp hq hn hd
  · rfl

theorem negative_degree (h : Solution a b r s (binLeft m s) (binRight m r) D)
    (hsm : s ≤ m*r) (p : ℕ) (hp : p ≤ a) :
    (negativeRows b D p).natDegree ≤ m*p := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro q hq
  refine negative_support h p hp q (by omega) ?_
  have he : s*p ≤ r*q := by
    calc
      _ ≤ m*r*p := Nat.mul_le_mul_right p hsm
      _ = r*(m*p) := by ring
      _ ≤ r*q := Nat.mul_le_mul_left r hq.le
  rw [delta, sub_nonneg]
  exact_mod_cast he

theorem low_eq (h : Solution a b r s (binLeft m s) (binRight m r) D)
    (he : Related m r s a E (negativeRows b D)) (hs : b ≤ s)
    (q : ℕ) (hq : q ≤ b) : ∀ p ≤ a, pad m r E p q = (D p q).1 := by
  refine conv_cancel (n := m*(s-q)) (f := fun i => pad m r E i q)
    (g := fun i => (D i q).1) ?_
  intro p hp
  have hd := (balance_iff (D := D) (m := m) (r := r) (s := s) (p := p) (q := q)).mp
    (h.balance p q hp hq)
  rw [he.low q (hq.trans hs) p hp, hd, ← row_conv]
  apply conv_congr
  intro i hi
  rw [negative_coeff, ite_eq_left (hi.trans hq)]

structure Lifted (m r s a b : ℕ) (D : Table ℤ) (E N : Rows) : Prop where
  relation : Related m r s a E N
  eDegree : ∀ p ≤ a, (E p).natDegree ≤ m*p
  nDegree : ∀ p ≤ a, (N p).natDegree ≤ m*p
  zeroE : (E 0).coeff 0 = 1
  zeroN : (N 0).coeff 0 = 1
  pos : ∀ p ≤ a, ∀ q, p+q ≠ 0 → delta r s p q ≤ 0 → (E p).coeff q = 0
  neg : ∀ p ≤ a, ∀ q, p+q ≠ 0 → 0 ≤ delta r s p q → (N p).coeff q = 0
  target : (E a).coeff b = (D a b).1

theorem exists_lift (ha : 0 < a) (hr : a < r) (hs : b < s)
    (hd : delta r s a b = 1) (hb : b < m*a)
    (h : Solution a b r s (binLeft m s) (binRight m r) D) :
    ∃ E N, Lifted m r s a b D E N := by
  have hsm := (reflected_frame ha hr hd hb).1
  have hn := negative_degree h hsm.le
  obtain ⟨E,he,hrel⟩ := related_exists hr.le (negativeRows b D) hn s
  have eqn := low_eq h hrel hs.le
  have hz (p : ℕ) (hp : p ≤ a) (q : ℕ) (hne : p+q ≠ 0) (hq : delta r s p q ≤ 0) :
      «conv» (m*(r-p)) (E p).coeff q = 0 := by
    have hl : q ≤ b := by
      by_contra! hlt
      have hu := mul_le_mul_of_nonneg_left (show (p : ℤ) ≤ a by exact_mod_cast hp)
        (Int.natCast_nonneg s)
      have hv := mul_le_mul_of_nonneg_left (show (b : ℤ) ≤ q by exact_mod_cast hlt.le)
        (Int.natCast_nonneg r)
      unfold delta at hd hq
      omega
    rw [row_conv, eqn q hl p hp, h.plus p q hp hl hne hq]
  refine ⟨E,negativeRows b D,hrel,he,hn,?_,?_,?_,negative_support h,?_⟩
  · have h₀ := eqn 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    rw [← row_conv, conv_head, h.origin] at h₀
    simpa using h₀
  · rw [negative_coeff, ite_eq_left (Nat.zero_le _), h.origin]
  · intro p hp q hne hq
    exact unpad_zero (ha.trans hr) (E p).coeff
      (fun i _ => hz p hp i) hne hq
  · exact (unpad_primitive (n := m*(r-a)) ha hr hd (E a).coeff
      (fun i _ => hz a le_rfl i (by omega))).trans
        ((row_conv m r E a b).trans (eqn b le_rfl a le_rfl))

end BLMMRPrimitive.Mutation
end
