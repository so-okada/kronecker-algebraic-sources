import KroneckerBLMMRPrimitive

/-!
# The strict frame after reflection and transposition

Both the dimension vector and the frame undergo the same transformation.
The two sign reversals cancel in the determinant.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Mutation
open Recurrence

theorem reflected_delta {m p q r s : ℕ} (hs : s ≤ m*r) (hq : q ≤ m*p) :
    delta (m*r-s) r q p = delta r s p (m*p-q) := by
  unfold delta
  rw [Nat.cast_sub hs, Nat.cast_sub hq, Nat.cast_mul, Nat.cast_mul]
  ring

theorem reflected_frame {m a b r s : ℕ} (ha : 0 < a) (hr : a < r)
    (hd : delta r s a b = 1) (hb : b < m*a) :
    s < m*r ∧ m*a-b < m*r-s ∧ delta (m*r-s) r (m*a-b) a = 1 := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hr' : (a : ℤ) < r := by exact_mod_cast hr
  have hb' : (b : ℤ) < (m : ℤ)*a := by exact_mod_cast hb
  have hgap : (m : ℤ)*a-b < (m : ℤ)*r-s := by
    have hpos := mul_pos (sub_pos.mpr hr') (sub_pos.mpr hb')
    by_contra hn
    have hle := mul_le_mul_of_nonneg_left (not_lt.mp hn) ha'.le
    unfold delta at hd
    linarith only [hd, hpos, hle]
  have hs : s < m*r := by
    have h := sub_pos.mp ((sub_pos.mpr hb').trans hgap)
    exact_mod_cast h
  refine ⟨hs, ?_, ?_⟩
  · have h : ((m*a-b : ℕ) : ℤ) < ((m*r-s : ℕ) : ℤ) := by
      rw [Nat.cast_sub hb.le, Nat.cast_sub hs.le, Nat.cast_mul, Nat.cast_mul]
      exact hgap
    exact_mod_cast h
  · rw [reflected_delta hs.le (Nat.sub_le (m*a) b), Nat.sub_sub_self hb.le, hd]

theorem coprime_reflect {m a b : ℕ} (hc : a.Coprime b) (hb : b ≤ m*a) :
    (m*a-b).Coprime a := by
  change Nat.gcd (m*a-b) a = 1
  apply Nat.dvd_one.mp
  rw [← hc.gcd_eq_one]
  have ha := Nat.gcd_dvd_right (m*a-b) a
  have hd := Nat.dvd_sub (dvd_mul_of_dvd_right ha m) (Nat.gcd_dvd_left (m*a-b) a)
  rw [Nat.sub_sub_self hb] at hd
  exact Nat.dvd_gcd ha hd

end BLMMRPrimitive.Mutation
