import KroneckerBLMMRReflectionInput

/-!
# The reflected solution

On the second rectangle, the two indices are interchanged. Reversal
is about mp for an unpadded row and about mr for a padded row.
The sign of the cut is restored by transposition.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Mutation
open Polynomial Recurrence

variable {m a b r s : ℕ} {D : Table ℤ} {E N : Rows}

def reflected (m r : ℕ) (E N : Rows) : Table ℤ :=
  fun q p => (turn m E p q, pad m r N p (m*r-q))

private theorem turn_support {p q : ℕ} {F : Rows}
    (hs : s ≤ m*r) (hdeg : (F p).natDegree ≤ m*p) (hne : q+p ≠ 0)
    (hz : ∀ j, p+j ≠ 0 → delta r s p j ≤ 0 → (F p).coeff j = 0)
    (hd : delta (m*r-s) r q p ≤ 0) : turn m F p q = 0 := by
  rw [turn, reverse_coeff hdeg]
  by_cases hq : q ≤ m*p
  · have hp : p ≠ 0 := by
      intro he
      rw [he, mul_zero] at hq
      omega
    rw [ite_eq_left hq]
    apply hz _ (by omega)
    rw [reflected_delta hs hq] at hd
    exact hd
  · exact ite_eq_right hq

private theorem neg_support {p q : ℕ} (z : Lifted m r s a b D E N)
    (hr : a < r) (hs : s ≤ m*r) (hp : p ≤ a) (hq : q ≤ m*r) (hne : q+p ≠ 0)
    (hd : 0 ≤ delta (m*r-s) r q p) : pad m r N p (m*r-q) = 0 := by
  rw [← turn_conv (hp.trans hr.le) N (z.nDegree p hp) q hq]
  have neg (i : ℕ) : delta r (m*r-s) p i = - delta (m*r-s) r i p := by
    unfold delta
    ring
  refine pad_zero (r := r) (s := m*r-s) (p := p) (by omega) (turn m N p) ?_
    (by omega) (by rw [neg]; omega)
  intro i _ hn hi
  rw [turn, reverse_coeff (z.nDegree p hp)]
  by_cases h : i ≤ m*p
  · have hp' : p ≠ 0 := by
      intro he
      rw [he, mul_zero] at h
      omega
    rw [ite_eq_left h]
    apply z.neg p hp _ (by omega)
    rw [neg, reflected_delta hs h] at hi
    omega
  · exact ite_eq_right h

theorem Lifted.solution (z : Lifted m r s a b D E N) (hr : a < r)
    (hs : s < m*r) (ht : m*a-b < m*r-s) :
    Solution (m*a-b) a (m*r-s) r (binLeft m r) (binRight m (m*r-s))
      (reflected m r E N) := by
  have hh : ∀ q ≤ m*a-b, q ≤ m*r := fun q hq => by omega
  refine ⟨?_,?_,?_,?_⟩
  · apply Prod.ext
    · change turn m E 0 0 = 1
      rw [turn, reverse_coeff (z.eDegree 0 (Nat.zero_le _))]
      simp [z.zeroE]
    · change pad m r N 0 (m*r-0) = 1
      rw [← turn_conv (Nat.zero_le _) N (z.nDegree 0 (Nat.zero_le _)) 0 (Nat.zero_le _),
        conv_head, turn, reverse_coeff (z.nDegree 0 (Nat.zero_le _))]
      simp [z.zeroN]
  · intro q p hq hp
    rw [balance_iff]
    change «conv» (m*(r-p)) (turn m E p) q =
      «conv» (m*(m*r-s-q)) (fun i => pad m r N i (m*r-q)) p
    rw [turn_conv (hp.trans hr.le) E (z.eDegree p hp) q (hh q hq),
      show m*r-s-q = m*r-q-s by omega]
    exact (z.relation.high (m*r-q) (by omega) p hp).symm
  · intro q p _ hp hn hd
    exact turn_support hs.le (z.eDegree p hp) hn (z.pos p hp) hd
  · intro q p hq hp hn hd
    exact neg_support z hr hs.le hp (hh q hq) hn hd

theorem Lifted.reflected_target (z : Lifted m r s a b D E N) (hb : b ≤ m*a) :
    (reflected m r E N (m*a-b) a).1 = (D a b).1 := by
  change turn m E a (m*a-b) = _
  rw [turn, reverse_coeff (z.eDegree a le_rfl), ite_eq_left (Nat.sub_le _ _),
    Nat.sub_sub_self hb, z.target]

end BLMMRPrimitive.Mutation
end
