import KroneckerBLMMRPrimitive
import KroneckerBLMMRExchangeBinomial
import KroneckerBLMMRExchangeSupport

/-!
# Pairing two counts of compatible gradings

Pair a positive frame with a negative frame at complementary indices
of the same rectangle. In each row the two numbers of free vertical
edges add to s + v − b. When this sum is divisible by N times a!,
only the constant term of the combined binomial kernel survives modulo N.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence
open scoped BigOperators

variable {m a b r s u v N : ℕ}

/-- The coefficient at (a,b) of the product of the two compatible counts. -/
def pairCount (m a b r s u v : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (b+1), ∑ p ∈ Finset.range (a+1),
    totalCount m r s p q * totalCount m u v (a-p) (b-q)

private theorem rectangle_flip (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ q ∈ Finset.range (b+1), ∑ p ∈ Finset.range (a+1), f p q) =
      ∑ p ∈ Finset.range (a+1), ∑ q ∈ Finset.range (b+1), f (a-p) (b-q) := by
  rw [Finset.sum_comm, ← Finset.sum_range_reflect
    (fun p => ∑ q ∈ Finset.range (b+1), f p q) (a+1)]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro p _
  simpa only [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun q => f (a-p) q) (b+1)).symm

/-- Reversing both paths also exchanges the two factors. -/
theorem pairCount_swap (m a b : ℕ) (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    pairCount m a b r s u v = pairCount m b a v u s r := by
  unfold pairCount
  rw [rectangle_flip a b (fun p q => totalCount m r s p q * totalCount m u v (a-p) (b-q))]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hp' := Finset.mem_range.mp hp
  have hq' := Finset.mem_range.mp hq
  rw [show a-(a-p) = p by omega, show b-(b-q) = q by omega,
    totalCount_swap m r s _ _ hr hs, totalCount_swap m u v _ _ hu hv, Nat.mul_comm]

private theorem sum_modEq {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, Nat.ModEq N (f i) (g i)) :
    Nat.ModEq N (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem pairCount_mod (ha : 0 < a) (hb : 0 < b) (hr : a < r) (hs : b < s)
    (hu : a < u) (hv : b < v) (hd : delta r s a b = 1) (he : delta v u b a = 1)
    (hdiv : N * a.factorial ∣ s+v-b) :
    Nat.ModEq N (pairCount m a b r s u v) (directPlus m r s a b) := by
  rw [← pair_single (m := m) ha hb hr hs hu hv hd he]
  unfold pairCount
  apply sum_modEq
  intro q hq
  have h₁ (p : ℕ) := Erasure.total_convolution m r s p q
    (ha.trans hr) (hb.trans hs) (by omega)
  have h₂ (p : ℕ) := Erasure.total_convolution m u v p (b-q)
    (ha.trans hu) (hb.trans hv) (by omega)
  have hmod : N * a.factorial ∣ m*(s-q) + m*(v-(b-q)) := by
    rw [← Nat.mul_add, show s-q+(v-(b-q)) = s+v-b by omega]
    exact dvd_mul_of_dvd_right hdiv m
  simp only [h₁, h₂]
  exact convolution_mod hmod (fun p => directPlus m r s p q)
    (fun p => directPlus m u v p (b-q))

end BLMMRPrimitive
end
