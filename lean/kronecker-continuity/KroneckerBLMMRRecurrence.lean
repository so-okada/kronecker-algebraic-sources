import Mathlib

/-!
# Finite two-array recursion

The zeroth coefficient of each kernel is implicitly one.  The other
coefficients may lie in any commutative ring.  This covers binomial weights
and their Laurent deformations.  We specify values only inside the rectangle.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
namespace Recurrence

abbrev Table (R : Type*) := ℕ → ℕ → R × R
abbrev Kernel (R : Type*) := ℕ → ℕ → ℕ → R

variable {R : Type*} [CommRing R]

def delta (r s p q : ℕ) : ℤ := (r : ℤ) * q - (s : ℤ) * p

def leftTail (L : Kernel R) (D : Table R) (p q : ℕ) : R :=
  ∑ i ∈ Finset.range p, L p q (i + 1) * (D (p - (i + 1)) q).1

def rightTail (K : Kernel R) (D : Table R) (p q : ℕ) : R :=
  ∑ j ∈ Finset.range q, K p q (j + 1) * (D p (q - (j + 1))).2

def step (r s : ℕ) (L K : Kernel R) (D : Table R) : Table R := fun p q =>
  if p + q = 0 then (1, 1)
  else if 0 < delta r s p q then (rightTail K D p q - leftTail L D p q, 0)
  else (0, leftTail L D p q - rightTail K D p q)

/-- Away from zero the determinant is nonzero on our strict frame.
The two implications express both support restrictions independently. -/
structure Solution (a b r s : ℕ) (L K : Kernel R) (D : Table R) : Prop where
  origin : D 0 0 = (1, 1)
  balance : ∀ p q, p ≤ a → q ≤ b →
    (D p q).1 + leftTail L D p q = (D p q).2 + rightTail K D p q
  plus : ∀ p q, p ≤ a → q ≤ b → p + q ≠ 0 → delta r s p q ≤ 0 → (D p q).1 = 0
  minus : ∀ p q, p ≤ a → q ≤ b → p + q ≠ 0 → 0 ≤ delta r s p q → (D p q).2 = 0

variable {a b r s : ℕ} {L K : Kernel R} {D E : Table R}

theorem Solution.fixed (h : Solution a b r s L K D)
    (p q : ℕ) (hp : p ≤ a) (hq : q ≤ b) : D p q = step r s L K D p q := by
  have he := h.balance p q hp hq
  by_cases hz : p + q = 0
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst p
    subst q
    simpa [step] using h.origin
  rw [step, ite_eq_right hz]
  by_cases hd : 0 < delta r s p q
  · have hm := h.minus p q hp hq hz hd.le
    rw [ite_eq_left hd]
    refine Prod.ext ?_ hm
    change (D p q).1 = rightTail K D p q - leftTail L D p q
    rw [eq_sub_iff_add_eq, he, hm, zero_add]
  · have ht := h.plus p q hp hq hz (le_of_not_gt hd)
    rw [ite_eq_right hd]
    refine Prod.ext ht ?_
    change (D p q).2 = leftTail L D p q - rightTail K D p q
    rw [eq_sub_iff_add_eq, ← he, ht, zero_add]

theorem step_congr (r s : ℕ) (L K : Kernel R) (p q : ℕ)
    (h : ∀ i j, i ≤ p → j ≤ q → i + j < p + q → D i j = E i j) :
    step r s L K D p q = step r s L K E p q := by
  have hl : leftTail L D p q = leftTail L E p q := by
    unfold leftTail
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [h (p - (i + 1)) q (by omega) le_rfl (by omega)]
  have hr : rightTail K D p q = rightTail K E p q := by
    unfold rightTail
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [h p (q - (j + 1)) le_rfl (by omega) (by omega)]
  simp only [step, hl, hr]

/-- Any two arrays satisfying the equations agree on the whole rectangle. -/
theorem unique (hD : Solution a b r s L K D) (hE : Solution a b r s L K E)
    (p q : ℕ) (hp : p ≤ a) (hq : q ≤ b) : D p q = E p q := by
  suffices h : ∀ n i j : ℕ, i ≤ a → j ≤ b → i + j ≤ n → D i j = E i j from
    h (p + q) p q hp hq le_rfl
  intro n
  induction n with
  | zero =>
    intro i j _ _ hij
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i
    subst j
    exact hD.origin.trans hE.origin.symm
  | succ n ih =>
    intro i j hi hj hij
    rw [hD.fixed i j hi hj, hE.fixed i j hi hj]
    apply step_congr
    intro x y hx hy hxy
    exact ih x y (hx.trans hi) (hy.trans hj) (by omega)

/-- Synchronous iteration, with one additional diagonal fixed per round. -/
def iterate (r s : ℕ) (L K : Kernel R) : ℕ → Table R
  | 0 => fun _ _ => (0, 0)
  | n + 1 => step r s L K (iterate r s L K n)

theorem stable (r s : ℕ) (L K : Kernel R) (n p q : ℕ) (h : p + q < n) :
    iterate r s L K (n+1) p q = iterate r s L K n p q := by
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    simp only [iterate]
    apply step_congr
    intro i j _ _ hij
    exact ih i j (by omega)

def solve (a b r s : ℕ) (L K : Kernel R) : Table R := iterate r s L K (a + b + 1)

theorem solve_spec (a b r s : ℕ) (L K : Kernel R)
    (hn : ∀ p q, p ≤ a → q ≤ b → p + q ≠ 0 → delta r s p q ≠ 0) :
    Solution a b r s L K (solve a b r s L K) := by
  have fixpt (p q : ℕ) (hp : p ≤ a) (hq : q ≤ b) :
      solve a b r s L K p q = step r s L K (solve a b r s L K) p q := by
    unfold solve
    exact (stable r s L K (a + b + 1) p q (by omega)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fixpt 0 0 (Nat.zero_le _) (Nat.zero_le _)]
    simp [step]
  · intro p q hp hq
    rw [fixpt p q hp hq]
    by_cases hz : p + q = 0
    · have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst p
      subst q
      simp [step, leftTail, rightTail]
    rw [step, ite_eq_right hz]
    by_cases hd : 0 < delta r s p q <;> simp [hd]
  · intro p q hp hq hz hd
    rw [fixpt p q hp hq, step, ite_eq_right hz, ite_eq_right (not_lt.mpr hd)]
  · intro p q hp hq hz hd
    have ht : 0 < delta r s p q := lt_of_le_of_ne hd (Ne.symm (hn p q hp hq hz))
    rw [fixpt p q hp hq, step, ite_eq_right hz, ite_eq_left ht]

/-- Transport the recurrence under coefficient specialization. -/
theorem Solution.map {S : Type*} [CommRing S] (h : Solution a b r s L K D)
    (f : R →+* S) : Solution a b r s
      (fun p q i => f (L p q i)) (fun p q j => f (K p q j))
      (fun p q => (f (D p q).1, f (D p q).2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h.origin]
  · intro p q hp hq
    simpa only [map_add, leftTail, rightTail, map_sum, map_mul] using
      congrArg f (h.balance p q hp hq)
  · intro p q hp hq hz hd
    simp [h.plus p q hp hq hz hd]
  · intro p q hp hq hz hd
    simp [h.minus p q hp hq hz hd]

def binLeft (m s : ℕ) : Kernel ℤ := fun _ q i => (m * (s - q)).choose i
def binRight (m r : ℕ) : Kernel ℤ := fun p _ j => (m * (r - p)).choose j

end Recurrence
end BLMMRPrimitive
