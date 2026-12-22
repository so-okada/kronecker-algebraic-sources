import KroneckerDirectCoprimePosition
import KroneckerPublishedEnumerationApplication

/-! The primitive period and the position of a complete shadow. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BLMMR410
open KroneckerDyck KroneckerSourceMaximalPath KroneckerColoring

structure Ray where
  a : ℕ
  b : ℕ
  g : ℕ
  L : ℤ
  q : ℤ
  ha : 0 < a
  hb : 0 < b
  hg : 0 < g
  period : L * g = (a : ℤ) + b
  height : q * g = b

structure Frame (r : Ray) where
  x : ℕ
  y : ℕ
  shape : ℕ → Bool
  hx : r.a ≤ x
  hy : r.b ≤ y
  det : (x : ℤ) * r.b - y * r.a = r.g
  maximal : Maximal x y shape

variable {r : Ray}

theorem Ray.positive (r : Ray) : 0 < r.L := by
  have h := r.period
  have ha := r.ha
  have hg := r.hg
  by_contra! h'
  have := mul_nonpos_of_nonpos_of_nonneg h' (Int.natCast_nonneg r.g)
  omega

namespace Frame
variable (D : Frame r)
abbrev n := D.x + D.y
abbrev φ (i : ℕ) : ℤ := coord D.x D.y i

theorem xpos : 0 < D.x := r.ha.trans_le D.hx
theorem ypos : 0 < D.y := r.hb.trans_le D.hy

theorem large : r.a + r.b < D.n := by
  have h := D.det
  have hx := D.hx
  have hy := D.hy
  have hg := r.hg
  unfold n
  by_contra! h'
  rw [show D.x = r.a by omega, show D.y = r.b by omega, mul_comm] at h
  omega

theorem positive : 0 < D.n := Nat.zero_le _ |>.trans_lt D.large

theorem primitive : r.L * D.y + 1 = r.q * D.n := by
  apply mul_right_cancel₀ (show (r.g : ℤ) ≠ 0 by exact_mod_cast r.hg.ne')
  unfold n
  push_cast
  linear_combination (D.y : ℤ) * r.period - ((D.x : ℤ) + D.y) * r.height - D.det

theorem bounds (i : ℕ) : 0 ≤ D.φ i ∧ D.φ i < D.n := by
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast coord_bound D.positive i⟩

theorem agrees (i : ℕ) (hi : i < D.n) :
    D.shape i = pathShape D.x D.y i := by
  have h := dyck_maximal D.xpos D.ypos
  have eq (j : ℕ) (hj : j ≤ D.n) :
      VEdges D.shape j = VEdges (pathShape D.x D.y) j :=
    le_antisymm (h.2 _ D.maximal.1 j hj) (D.maximal.2 _ h.1 j hj)
  have hs := eq (i+1) hi
  rw [vedges_succ, vedges_succ, eq i hi.le] at hs
  cases ha : D.shape i <;> cases hb : pathShape D.x D.y i <;> simp_all

theorem step (i : ℕ) :
    D.φ (i+1) = D.φ i + D.y - (if D.φ i < D.x then 0 else (D.n : ℤ)) := by
  unfold φ n
  rw [coord_step D.xpos D.ypos]
  split_ifs <;> omega

theorem multiple (i : ℕ) : ∃ k : ℤ, r.L * D.φ i + i = k * D.n := by
  induction i with
  | zero => exact ⟨0, by simp [φ, coord]⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    rw [D.step, Nat.cast_succ]
    split
    · exact ⟨k+r.q, by linear_combination hk + D.primitive⟩
    · exact ⟨k+r.q-r.L, by linear_combination hk + D.primitive⟩

/-- Each affordable shadow passes the same vertex of the cyclic word. -/
theorem crosses {c u e : ℕ} (hc : c < D.n) (hu : u ≤ e) (he : e < D.n)
    (hb : D.φ (c+u) + D.n - D.φ (c+e) ≤ r.g) :
    ∃ z : ℕ, c+u ≤ z ∧ z ≤ c+e ∧ (z = 0 ∨ z = D.n) ∧
      (z : ℤ) = (c : ℤ) + u + r.L * D.φ (c+u) := by
  obtain ⟨k,hk⟩ := D.multiple (c+u)
  obtain ⟨l,hl⟩ := D.multiple (c+e)
  rw [Nat.cast_add c u] at hk
  rw [Nat.cast_add c e] at hl
  have h₁ := (D.bounds (c+u)).1
  have h₂ := (D.bounds (c+e)).2
  have h₃ := mul_le_mul_of_nonneg_left hb r.positive.le
  rw [r.period] at h₃
  have h₄ := mul_nonneg r.positive.le h₁
  have h₅ := mul_lt_mul_of_pos_left h₂ r.positive
  have hn : (r.a : ℤ) + r.b < D.n := by exact_mod_cast D.large
  have eq : k = l - r.L := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hle : k+1 ≤ l-r.L := by omega
      have := mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg D.n)
      have hgap : (e : ℤ) < D.n := by exact_mod_cast he
      linarith
    · have hle : l-r.L+1 ≤ k := by omega
      have := mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg D.n)
      have hue : (u : ℤ) ≤ e := by exact_mod_cast hu
      linarith
  have hbnd : k * D.n ≤ (c : ℤ)+e := by
    rw [eq]
    linarith
  have hk' : k = 0 ∨ k = 1 := by
    have hn' : (0 : ℤ) < D.n := by exact_mod_cast D.positive
    by_contra! h
    rcases lt_or_ge k 0 with h'|h'
    · have := mul_neg_of_neg_of_pos h' hn'
      omega
    · have := mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) hn'.le
      omega
  rcases hk' with h|h <;> rw [h] at hk hbnd
  · simp only [zero_mul] at hk hbnd
    exact ⟨0, by omega, by omega, Or.inl rfl, by omega⟩
  · simp only [one_mul] at hk hbnd
    exact ⟨D.n, by omega, by omega, Or.inr rfl, by omega⟩

end Frame
end BLMMR410
