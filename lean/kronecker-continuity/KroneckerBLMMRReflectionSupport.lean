import KroneckerBLMMRReflectionKernel
import KroneckerBLMMRPrimitive

/-!
# Binomial convolution preserves the positive determinant cut

At fixed first coordinate the determinant increases strictly along a row.
Thus the excluded entries form an initial segment. On a row through a
primitive endpoint the convolution tail vanishes at that endpoint.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Mutation
open Recurrence

private theorem delta_strict {r s p i q : ℕ} (hr : 0 < r) (hi : i < q) :
    delta r s p i < delta r s p q := by
  have hm : (r : ℤ) * i < (r : ℤ) * q :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hi) (by exact_mod_cast hr)
  unfold delta
  omega

private theorem zero_prefix {r s p q : ℕ} (hr : 0 < r) (f : ℕ → ℤ)
    (hz : ∀ i ≤ q, p + i ≠ 0 → delta r s p i ≤ 0 → f i = 0)
    (hne : p + q ≠ 0) (hd : delta r s p q ≤ 0) :
    ∀ i ≤ q, f i = 0 := by
  have hp : p ≠ 0 := by
    intro he
    subst p
    have hlt := delta_strict (s := s) (p := 0) hr (show 0 < q by omega)
    rw [show delta r s 0 0 = 0 by simp [delta]] at hlt
    exact (not_lt_of_ge hd) hlt
  intro i hi
  apply hz i hi (by omega)
  rcases lt_or_eq_of_le hi with hl | rfl
  · exact (delta_strict (s := s) (p := p) hr hl).le.trans hd
  · exact hd

theorem unpad_zero {r s p q n : ℕ} (hr : 0 < r) (f : ℕ → ℤ)
    (hz : ∀ i ≤ q, p + i ≠ 0 → delta r s p i ≤ 0 → «conv» n f i = 0)
    (hne : p + q ≠ 0) (hd : delta r s p q ≤ 0) : f q = 0 := by
  have h := zero_prefix hr («conv» n f) hz hne hd
  refine conv_cancel (a := q) (n := n) (f := f) (g := fun _ => 0) ?_ q le_rfl
  intro i hi
  rw [h i hi]
  simp [«conv»]

theorem unpad_primitive {r s a b n : ℕ} (ha : 0 < a) (hr : a < r)
    (hd : delta r s a b = 1) (f : ℕ → ℤ)
    (hz : ∀ i ≤ b, delta r s a i ≤ 0 → «conv» n f i = 0) :
    f b = «conv» n f b := by
  have hr' := ha.trans hr
  have hlow (i : ℕ) (hi : i < b) : f i = 0 := by
    have hlt := delta_strict (s := s) (p := a) hr' hi
    exact unpad_zero (s := s) (p := a) (q := i) (n := n) hr' f
      (fun j hj _ => hz j (hj.trans hi.le)) (by omega) (by omega)
  have htail : (∑ j ∈ Finset.range b, (n.choose (j + 1) : ℤ) * f (b - (j + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hlow (b - (j + 1)) (by omega), mul_zero]
  rw [conv_head, htail, add_zero]

theorem pad_zero {r s p q n : ℕ} (hr : 0 < r) (f : ℕ → ℤ)
    (hz : ∀ i ≤ q, p + i ≠ 0 → delta r s p i ≤ 0 → f i = 0)
    (hne : p + q ≠ 0) (hd : delta r s p q ≤ 0) : «conv» n f q = 0 := by
  have h := zero_prefix hr f hz hne hd
  rw [conv_flip]
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_zero]

end BLMMRPrimitive.Mutation
