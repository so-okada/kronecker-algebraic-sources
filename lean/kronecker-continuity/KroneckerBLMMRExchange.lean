import KroneckerBLMMRPrimitive
import KroneckerBLMMRExchangePair

/-!
# Exchange of the two primitive counting coefficients

Choose two frames whose sum is (t+1)(a,b), with t divisible by
both N times a! and N times b!. Pairing the compatible counts gives
a congruence between the two tight counts. Frame independence lets us
take N larger than both counts, so the congruence implies equality.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence

variable {m a b r s N : ℕ}

private theorem complementary_frame (ha : 0 < a) (hb : 0 < b)
    (hd : delta r s a b = 1) (hN : 0 < N) :
    ∃ u v : ℕ, a < u ∧ b < v ∧ delta v u b a = 1 ∧
      N * a.factorial ∣ s+v-b ∧ N * b.factorial ∣ u+r-a := by
  let t := N * a.factorial * b.factorial * (r+s+1)
  have hpos : 0 < N * a.factorial * b.factorial :=
    Nat.mul_pos (Nat.mul_pos hN (Nat.factorial_pos a)) (Nat.factorial_pos b)
  have ht : r+s+1 ≤ t := Nat.le_mul_of_pos_left _ hpos
  have hr := Nat.le_mul_of_pos_right t ha
  have hs := Nat.le_mul_of_pos_right t hb
  let u := t*a-r+a
  let v := t*b-s+b
  have h₁ : r+u = t*a+a := by unfold u; omega
  have h₂ : s+v = t*b+b := by unfold v; omega
  refine ⟨u, v, by omega, by omega, ?_, ?_, ?_⟩
  · have h₁' : (r : ℤ) + u = (t : ℤ)*a+a := by exact_mod_cast h₁
    have h₂' : (s : ℤ) + v = (t : ℤ)*b+b := by exact_mod_cast h₂
    unfold delta at hd ⊢
    linear_combination hd + (a : ℤ) * h₂' - (b : ℤ) * h₁'
  · rw [show s+v-b = t*b by omega]
    exact ⟨b.factorial * (r+s+1) * b, by unfold t; ring⟩
  · rw [show u+r-a = t*a by omega]
    exact ⟨a.factorial * (r+s+1) * a, by unfold t; ring⟩

theorem coefficient_exchange {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      PowerSeries.coeff 1 (BLMMR410.witness.wall m b a) := by
  obtain ⟨r,s,hr,hs,hd⟩ := strict_frame ha hb hc
  obtain ⟨x,y,hx,hy,hxy⟩ := strict_frame hb ha hc.symm
  let N := directPlus m r s a b + directPlus m x y b a + 1
  have hl : directPlus m r s a b < N := by unfold N; omega
  have hk : directPlus m x y b a < N := by unfold N; omega
  have hd' : delta r s a b = 1 := hd
  obtain ⟨u,v,hu,hv,he,h₁,h₂⟩ := complementary_frame ha hb hd' (show 0 < N by omega)
  have hleft := pairCount_mod (m := m) ha hb hr hs hu hv hd' he h₁
  have hright := pairCount_mod (m := m) hb ha hv hu hs hr he hd' h₂
  rw [pairCount_swap m a b (ha.trans hr) (hb.trans hs) (ha.trans hu) (hb.trans hv)] at hleft
  have hpair := hleft.symm.trans hright
  have hframe : directPlus m v u b a = directPlus m x y b a := by
    have h₃ := counting_linear hm hb ha hc.symm hv.le hu.le he
    have h₄ := counting_linear hm hb ha hc.symm hx.le hy.le hxy
    exact_mod_cast h₃.symm.trans h₄
  rw [hframe] at hpair
  unfold Nat.ModEq at hpair
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hk] at hpair
  rw [counting_linear hm ha hb hc hr.le hs.le hd,
    counting_linear hm hb ha hc.symm hx.le hy.le hxy, hpair]

end BLMMRPrimitive
