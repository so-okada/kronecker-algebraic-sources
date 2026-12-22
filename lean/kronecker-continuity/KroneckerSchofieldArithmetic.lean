import KroneckerNullRootExclusion

/-! The dimension deficit for a nonzero proper invariant pair of nonnegative weight. -/

set_option autoImplicit false
namespace KroneckerSchofield

/-- Separate the negative Tits form from the subrepresentation weight. -/
theorem deficit_identity (m a b u v : ℤ) :
    a*b * (m*u*(b-v) - (u*(a-u) + v*(b-v))) =
      -(a^2 + b^2 - m*a*b) * (u*(b-v)) +
        (b*u-a*v) * (a*u + b*(b-v)) := by
  ring

/-- The weight may vanish, even for a nonzero proper dimension pair. -/
theorem incidence_inequality (m a b u v : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hq : a^2 + b^2 - m*a*b < 0)
    (hu : 0 ≤ u) (hua : u ≤ a) (hv : 0 ≤ v) (hvb : v ≤ b)
    (hw : 0 ≤ b*u-a*v) (hn : ¬ (u = 0 ∧ v = 0)) (hp : ¬ (u = a ∧ v = b)) :
    u*(a-u) + v*(b-v) < m*u*(b-v) := by
  have hu' : 0 < u := by
    by_contra! h
    have he : u = 0 := le_antisymm h hu
    have hv' : 0 < v := lt_of_le_of_ne hv (fun e => hn ⟨he, e.symm⟩)
    rw [he, mul_zero] at hw
    exact (not_le.mpr (mul_pos ha hv')) (by linarith)
  have hd : 0 < b-v := by
    by_contra! h
    have he : v = b := by omega
    have hu'' : u < a := lt_of_le_of_ne hua (fun e => hp ⟨e, he⟩)
    rw [he] at hw
    linarith only [hw, mul_lt_mul_of_pos_left hu'' hb]
  have hpos : 0 < a*b * (m*u*(b-v) - (u*(a-u) + v*(b-v))) := by
    rw [deficit_identity]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hq) (mul_pos hu' hd))
      (mul_nonneg hw (add_nonneg (mul_nonneg ha.le hu) (mul_nonneg hb.le hd.le)))
  exact sub_pos.mp (pos_of_mul_pos_right hpos (mul_pos ha hb).le)

/-- In the integral problem the isotropic boundary contains no positive pair. -/
theorem strict_tits (m a b : ℕ) (hm : 3 ≤ m) (ha : 0 < a)
    (hq : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 0) :
    (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b < 0 := by
  exact lt_of_le_of_ne hq (fun h => ha.ne' (KroneckerNullRootExclusion.zero m hm a b h).1)

/-- The free coordinates are two graphs, m maps from u to v, and m maps
from the complementary c-dimensional source to the entire target. -/
theorem parameter_count_lt (m a b u v c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hq : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b < 0)
    (hac : u+c = a) (hbd : v+d = b) (hn : 0 < u+v) (hp : u+v < a+b)
    (hw : 0 ≤ (b : ℤ)*u - (a : ℤ)*v) :
    u*c + v*d + m*(u*v + c*b) < m*(a*b) := by
  have h : (u : ℤ)*(a-u) + (v : ℤ)*(b-v) < (m : ℤ)*u*(b-v) :=
    incidence_inequality m a b u v (by omega) (by omega) hq (by omega) (by omega)
      (by omega) (by omega) hw (by omega) (by omega)
  have hc : (a : ℤ) - u = c := by omega
  have hd : (b : ℤ) - v = d := by omega
  rw [hc, hd] at h
  have h' : u*c + v*d < m*u*d := by exact_mod_cast h
  calc
    _ < m*u*d + m*(u*v + c*b) := Nat.add_lt_add_right h' _
    _ = m*(a*b) := by rw [← hac, ← hbd]; ring

end KroneckerSchofield
