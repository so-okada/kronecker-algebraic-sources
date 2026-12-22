import KroneckerBLMMRReflectionLift
import KroneckerBLMMRReflectionKernel
import KroneckerBLMMRReflectionReverse
import KroneckerBLMMRPrimitive

/-!
# Binomial transforms on the two sides of the middle height

Pad each row of a triangular array by (1+y)^{m(r-p)}. A single
polynomial identity gives the balance equation up to height s and
its reversed version from height s to mr. All cancellations concern
finite prefixes of unit triangular binomial transforms.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Mutation
open Polynomial Recurrence

abbrev Rows := ℕ → Polynomial ℤ

def pad (m r : ℕ) (E : Rows) (p q : ℕ) : ℤ :=
  ((1+X)^(m*(r-p)) * E p).coeff q

def turn (m : ℕ) (E : Rows) (p q : ℕ) : ℤ :=
  (Polynomial.reflect (m*p) (E p)).coeff q

theorem conv_congr {f g : ℕ → ℤ} (n p : ℕ) (h : ∀ i ≤ p, f i = g i) :
    «conv» n f p = «conv» n g p := by
  unfold «conv»
  apply Finset.sum_congr rfl
  intro i _
  rw [h _ (Nat.sub_le p i)]

theorem row_conv (m r : ℕ) (E : Rows) (p q : ℕ) :
    «conv» (m*(r-p)) (E p).coeff q = pad m r E p q :=
  conv_poly _ _ _

theorem turn_conv {m r p : ℕ} (hr : p ≤ r) (E : Rows)
    (hE : (E p).natDegree ≤ m*p) (q : ℕ) (hq : q ≤ m*r) :
    «conv» (m*(r-p)) (turn m E p) q = pad m r E p (m*r-q) := by
  change «conv» _ (Polynomial.reflect (m*p) (E p)).coeff _ = _
  rw [conv_poly, ← reverse_pad hr (E p) hE, coeff_reflect, revAt_le hq]
  rfl

theorem balance_iff {m r s p q : ℕ} {D : Table ℤ} :
    ((D p q).1 + leftTail (binLeft m s) D p q =
      (D p q).2 + rightTail (binRight m r) D p q) ↔
    «conv» (m*(s-q)) (fun i => (D i q).1) p =
      «conv» (m*(r-p)) (fun j => (D p j).2) q := by
  rw [conv_head, conv_head]
  rfl

variable {m r s a : ℕ} {E N : Rows}

/-- The identity after clearing the common positive power. -/
def Related (m r s a : ℕ) (E N : Rows) : Prop :=
  ∀ q p : ℕ, p ≤ a →
    «conv» (m*s) (fun i => pad m r E i q) p =
      «conv» (m*q) (fun i => pad m r N i q) p

theorem related_exists (ha : a ≤ r) (N : Rows)
    (hN : ∀ p ≤ a, (N p).natDegree ≤ m*p) (s : ℕ) :
    ∃ E : Rows, (∀ p ≤ a, (E p).natDegree ≤ m*p) ∧ Related m r s a E N := by
  obtain ⟨E,hE,h⟩ := lifted_rows (s := s) ha N hN
  refine ⟨E,hE,?_⟩
  intro q p hp
  have he := congrArg (fun F : Polynomial ℤ => F.coeff q) (h p hp)
  rw [conv_flip, conv_flip]
  simpa only [finsetSum_coeff, Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_rowShift, pad] using he

theorem Related.low (h : Related m r s a E N) (q : ℕ) (hq : q ≤ s) :
    ∀ p ≤ a, «conv» (m*(s-q)) (fun i => pad m r E i q) p = pad m r N p q := by
  apply conv_cancel (n := m*q) (g := fun i => pad m r N i q)
  intro p hp
  rw [← conv_add, ← Nat.mul_add, Nat.add_sub_of_le hq]
  exact h q p hp

theorem Related.high (h : Related m r s a E N) (q : ℕ) (hq : s ≤ q) :
    ∀ p ≤ a, «conv» (m*(q-s)) (fun i => pad m r N i q) p = pad m r E p q := by
  apply conv_cancel (n := m*s) (g := fun i => pad m r E i q)
  intro p hp
  rw [← conv_add, ← Nat.mul_add, Nat.add_sub_of_le hq]
  exact (h q p hp).symm

end BLMMRPrimitive.Mutation
end
