import Mathlib

/-!
# The quadratic form on the fundamental region

For coprime dimensions with 2 ≤ a ≤ b the smallest possible pair is
(2,3). Two squares bound the loss in the quadratic form away from this
pair when 2b ≤ ma.
-/

set_option autoImplicit false
namespace BLMMRPrimitive

def normValue (m a b : ℕ) : ℤ :=
  (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b

theorem norm_exchange (m a b : ℕ) : normValue m a b = normValue m b a := by
  unfold normValue
  ring

theorem norm_reflection {m a b : ℕ} (hb : b ≤ m*a) :
    normValue m a b = normValue m (m*a-b) a := by
  unfold normValue
  rw [Nat.cast_sub hb, Nat.cast_mul]
  ring

theorem norm_core_gap {m a b : ℕ} (hm : 3 ≤ m) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : a.Coprime b) (hd : 2*b ≤ m*a) :
    normValue m a b + ((a : ℤ)-2)^2 + ((b : ℤ)-a-1)^2 ≤ 13 - 6*(m : ℤ) := by
  have hne : a ≠ b := by
    intro he
    have hg := hc.gcd_eq_one
    rw [he, Nat.gcd_self] at hg
    omega
  have hm' : 0 ≤ (m : ℤ)-3 := by omega
  have ha' : 0 ≤ (a : ℤ)-2 := by omega
  have hb' : 0 ≤ (b : ℤ)-a-1 := by omega
  have hd' : (2 : ℤ)*b ≤ (m : ℤ)*a := by exact_mod_cast hd
  have hu := mul_nonneg (mul_nonneg hm' ha') (show 0 ≤ (a : ℤ)+3 by omega)
  have hv := mul_nonneg hb' (sub_nonneg.mpr hd')
  unfold normValue
  linarith only [hu, hv, ha']

theorem norm_core {m a b : ℕ} (hm : 3 ≤ m) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : a.Coprime b) (hd : 2*b ≤ m*a) :
    normValue m a b ≤ 13 - 6*(m : ℤ) := by
  linarith only [norm_core_gap hm ha hab hc hd, sq_nonneg ((a : ℤ)-2),
    sq_nonneg ((b : ℤ)-a-1)]

theorem norm_core_eq {m a b : ℕ} (hm : 3 ≤ m) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : a.Coprime b) (hd : 2*b ≤ m*a) (he : normValue m a b = 13 - 6*(m : ℤ)) :
    a = 2 ∧ b = 3 := by
  have h := norm_core_gap hm ha hab hc hd
  have ha' := sq_nonneg ((a : ℤ)-2)
  have hb' := sq_nonneg ((b : ℤ)-a-1)
  have h₁ : ((a : ℤ)-2)^2 = 0 := by linarith only [h, he, ha', hb']
  have h₂ : ((b : ℤ)-a-1)^2 = 0 := by linarith only [h, he, ha', hb']
  rw [pow_two, mul_eq_zero] at h₁ h₂
  omega

end BLMMRPrimitive
