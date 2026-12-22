import KroneckerBLMMRFrameArithmetic

/-! Parametrizing all possible cuts by the starting coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BLMMR410
open KroneckerStack KroneckerCompatibility KroneckerDyck KroneckerTight
open KroneckerSourceIntervalCounts KroneckerSourceHorizontalShadow
open KroneckerSourceNaturalGradings KroneckerSourceGradingDictionary
open KroneckerDirectShadowBudget KroneckerSourcePeriodicSums
open KroneckerSourcePartitions KroneckerSourcePartitionSums
variable {r : Ray}

abbrev Ray.size (r : Ray) := r.a + r.b + 1

def offset (s : Fin r.g) := (r.L * s.val).toNat

theorem offset_eq (s : Fin r.g) : (offset s : ℤ) = r.L * s.val :=
  Int.toNat_of_nonneg (mul_nonneg r.positive.le (Int.natCast_nonneg _))

theorem offset_lt (s : Fin r.g) : offset s < r.a + r.b := by
  have h := mul_lt_mul_of_pos_left (show (s.val : ℤ) < r.g by exact_mod_cast s.isLt) r.positive
  rw [r.period, ← offset_eq s] at h
  omega

namespace Frame
variable (D : Frame r)

def start (s : Fin r.g) := D.n - offset s
theorem start_add (s : Fin r.g) : D.start s + offset s = D.n :=
  Nat.sub_add_cancel ((offset_lt s).trans D.large).le

theorem start_coord (s : Fin r.g) : D.φ (D.start s) = s.val := by
  let j := D.start s
  let v := KroneckerColoring.VEdges (pathShape D.x D.y) j
  have hj : (j : ℤ) + r.L * s.val = D.n := by
    rw [← offset_eq]
    exact_mod_cast D.start_add s
  have hi : D.φ j = (j : ℤ)*D.y - v*D.n := by
    unfold φ v n
    rw [coordinate_identity D.xpos D.ypos,Nat.cast_add]
    linear_combination (D.y : ℤ) * edge_count_sum (pathShape D.x D.y) j
  let k := (D.y : ℤ) - v - r.q*s.val
  have h : D.φ j - s.val = k * D.n := by
    unfold k
    linear_combination hi + (D.y : ℤ)*hj - (s.val : ℤ)*D.primitive
  have hg : (r.g : ℤ) ≤ (r.a : ℤ) + r.b := by
    rw [← r.period]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 ≤ r.L by have := r.positive; omega) (Int.natCast_nonneg r.g)
  have hs := s.isLt
  have h₁ := D.bounds j
  have h₂ := D.large
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with hn|hz|hp
    · have := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg D.n)
      rw [neg_one_mul] at this
      omega
    · exact hz
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg D.n)
      rw [one_mul] at this
      omega
  rw [hk,zero_mul] at h
  change D.φ j = _
  omega

private theorem criterion (s : Fin r.g) (i : ℕ) (hi : i < r.size)
    (k : ℤ) (hk : r.L * D.φ (D.start s+i) + i = (offset s : ℤ) + k * D.n) :
    D.φ (D.start s+i) < D.x ↔
      k < r.L-r.q ∨ (k = r.L-r.q ∧ offset s ≤ i) := by
  have hx : r.L * D.x = (r.L-r.q) * D.n + 1 := by
    have h := D.primitive
    unfold n at h ⊢
    rw [Nat.cast_add] at h ⊢
    linear_combination -h
  have hn := D.large
  have hs := offset_lt s
  have h₁ : (offset s : ℤ) < D.n := by omega
  have h₂ : (i : ℤ) < D.n := by unfold Ray.size at hi; omega
  have hi0 := Int.natCast_nonneg i
  have hs0 := Int.natCast_nonneg (offset s)
  rw [← mul_lt_mul_iff_right₀ r.positive,hx]
  rcases lt_trichotomy k (r.L-r.q) with h|h|h
  · have := mul_le_mul_of_nonneg_right (show k+1 ≤ r.L-r.q by omega)
      (Int.natCast_nonneg D.n)
    exact iff_of_true (by linarith) (Or.inl h)
  · rw [h] at hk ⊢
    omega
  · have := mul_le_mul_of_nonneg_right (show r.L-r.q+1 ≤ k by omega)
      (Int.natCast_nonneg D.n)
    exact iff_of_false (by linarith) (by omega)

/-- Cutting at a given phase produces the same word of length a+b+1 in
every admissible frame. The recurrence counts north steps in the window. -/
theorem same_window (B : Frame r) (s : Fin r.g) (i : ℕ) (hi : i < r.size) :
    (D.φ (D.start s+i) < D.x) ↔ (B.φ (B.start s+i) < B.x) := by
  have inv (j : ℕ) (hj : j ≤ i) :
      ∃ k : ℤ, ∀ C : Frame r,
        r.L * C.φ (C.start s+j) + j = (offset s : ℤ) + k * C.n := by
    induction j with
    | zero => exact ⟨0,fun C => by simp only [C.start_coord,offset_eq,
        Nat.cast_zero,zero_mul,add_zero]⟩
    | succ j ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      by_cases h : k < r.L-r.q ∨ (k = r.L-r.q ∧ offset s ≤ j)
      · refine ⟨k+r.q,?_⟩
        intro C
        have h' := (C.criterion s j (by omega) k (hk C)).mpr h
        rw [← Nat.add_assoc,C.step, ite_eq_left h',Nat.cast_succ]
        linear_combination hk C + C.primitive
      · refine ⟨k+r.q-r.L,?_⟩
        intro C
        have h' := mt (C.criterion s j (by omega) k (hk C)).mp h
        rw [← Nat.add_assoc,C.step, ite_eq_right h',Nat.cast_succ]
        linear_combination hk C + C.primitive
  obtain ⟨k,hk⟩ := inv i le_rfl
  exact (D.criterion s i hi k (hk D)).trans (B.criterion s i hi k (hk B)).symm

end Frame
end BLMMR410
