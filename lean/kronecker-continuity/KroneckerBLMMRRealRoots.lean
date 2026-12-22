import KroneckerBLMMRFundamentalNorm
import KroneckerBLMMRFundamentalInduction
import KroneckerBLMMRReflection
import KroneckerBLMMRExchange
import KroneckerBLMMROneSink
import KroneckerBLMMROutsideSink

/-!
# The primitive coefficient at nonnegative quadratic form

Exchange and reflection preserve both the coefficient and the quadratic
form. In the fundamental region the form is strictly negative. The remaining
cases reduce to the boundary (1,m) or to vanishing beyond the boundary.
-/

set_option autoImplicit false
namespace BLMMRPrimitive

theorem axis_nonnegative_norm {m b : ℕ} (hm : 3 ≤ m) (hb : 0 < b)
    (hn : 0 ≤ normValue m 1 b) : m ≤ b := by
  by_contra h
  have h₁ : 0 ≤ (b : ℤ)-1 := by omega
  have h₂ : 0 ≤ (m : ℤ)-b-1 := by omega
  have hm' : (3 : ℤ) ≤ m := by omega
  unfold normValue at hn
  rw [Nat.cast_one] at hn
  linarith only [mul_nonneg h₁ h₂, hm', hn]

theorem norm_outside_sink {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hout : m*a < b) :
    1 < normValue m a b := by
  have ha' : (1 : ℤ) ≤ a := by omega
  have hout' : (m : ℤ)*a < b := by exact_mod_cast hout
  have hp := mul_pos (sub_pos.mpr hout') (show (0 : ℤ) < b by omega)
  unfold normValue
  linarith only [hp, ha', sq_nonneg ((a : ℤ)-1)]

private theorem exterior_coefficient {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hout : m*a ≤ b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      if normValue m a b = 1 then (m : ℚ) else 0 := by
  rcases hout.eq_or_lt with he | hl
  · have hd : a ∣ Nat.gcd a b := by
      apply Nat.dvd_gcd (dvd_refl _)
      rw [← he]
      exact dvd_mul_left _ _
    rw [hc.gcd_eq_one] at hd
    have ha₁ := Nat.dvd_one.mp hd
    subst a
    rw [Nat.mul_one] at he
    subst b
    have hn : normValue m 1 m = 1 := by
      unfold normValue
      rw [Nat.cast_one]
      ring
    rw [coefficient_one_sink hm hb, Nat.choose_self, Nat.cast_one, mul_one, ite_eq_left hn]
  · rw [coefficient_outside_sink hm ha hb hc hl, ite_eq_right (norm_outside_sink ha hb hl).ne']

theorem coefficient_nonnegative_norm {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hn : 0 ≤ normValue m a b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      if normValue m a b = 1 then (m : ℚ) else 0 := by
  refine fundamental_induction (m := m) (fun u v => 0 ≤ normValue m u v →
    PowerSeries.coeff 1 (BLMMR410.witness.wall m u v) =
      if normValue m u v = 1 then (m : ℚ) else 0) ?_ ?_ ?_ ?_ ?_ a b ha hb hc hn
  · intro n hpos hnorm
    exact exterior_coefficient hm (by decide : 0 < 1) hpos (by simp)
      (by rw [Nat.mul_one]; exact axis_nonnegative_norm hm hpos hnorm)
  · intro u v hu hv hcop hbound _
    exact exterior_coefficient hm hu hv hcop hbound
  · intro u v hu hv hcop ih
    rw [coefficient_exchange hm hu hv hcop, norm_exchange m u v]
    exact ih
  · intro u v hu hv hcop hlt ih
    rw [coefficient_reflection hm hu hv hcop hlt, norm_reflection hlt.le]
    exact ih
  · intro u v hu huv hcop hbound hnorm
    have hneg := norm_core hm hu huv hcop hbound
    omega

theorem coefficient_real_root {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hn : normValue m a b = 1) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) := by
  rw [coefficient_nonnegative_norm hm ha hb hc (by omega), ite_eq_left hn]

end BLMMRPrimitive
