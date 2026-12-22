import KroneckerBLMMRSupport

/-!
# Vanishing beyond the horizontal grade bound

On a frame of height at least m times its width, the path coordinate
minus the width times the debt is nondecreasing. A later horizontal
edge in an active shadow would therefore start at a coordinate at least
the width. This rules out the witness required by compatibility at any
positive vertical edge of a tight grading.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerStack KroneckerCompatibility KroneckerWeights KroneckerDyck
open KroneckerSourceGradingDictionary KroneckerSourceIntervalCounts
open KroneckerSourceCompatibility KroneckerSourceHorizontalShadow

variable {m r s a b N : ℕ} {E : ℕ → Edge} {φ : ℕ → ℤ}

private theorem coordinate_debt_mono (hsteep : r*m ≤ s)
    (hg : ∀ i, (E i).grade ≤ m)
    (hstep : ∀ i, φ (i+1) = φ i + (s : ℤ) * hFlag (E i) - (r : ℤ) * vFlag (E i)) :
    Monotone (fun i => φ i - (r : ℤ) * debt E i) := by
  apply monotone_nat_of_le_succ
  intro i
  have hlocal : (r : ℤ) * (E i).debtChange ≤
      (s : ℤ) * hFlag (E i) - (r : ℤ) * vFlag (E i) := by
    have h := hg i
    cases he : E i with
    | H g =>
      rw [he] at h
      change g ≤ m at h
      simp only [Edge.debtChange, hFlag, vFlag, mul_one, mul_zero, sub_zero]
      exact_mod_cast (Nat.mul_le_mul_left r h).trans hsteep
    | V g => simp [Edge.debtChange, hFlag, vFlag]
  change φ i - (r : ℤ) * debt E i ≤ φ (i+1) - (r : ℤ) * debt E (i+1)
  rw [hstep, debt_step, mul_add]
  linarith only [hlocal]

theorem steep_vertical_zero (hsteep : r*m ≤ s)
    (hg : ∀ i, (E i).grade ≤ m)
    (hstep : ∀ i, φ (i+1) = φ i + (s : ℤ) * hFlag (E i) - (r : ℤ) * vFlag (E i))
    (hb : ∀ i, 0 ≤ φ i ∧ φ i < (r : ℤ) + s)
    (hc : Cyclic E N) (hsupp : Support E N) :
    vWeight E 0 N = 0 := by
  have hmono := coordinate_debt_mono hsteep hg hstep
  have hn (v : ℕ) (hv : v < N) : ¬ PositiveV E v := by
    intro hp
    obtain ⟨u, hu, huP, hsh⟩ := hsupp v hv hp
    obtain ⟨e, hue, hev, ⟨g, he⟩, _⟩ :=
      vertical_witness_on_shadow (hc u v hu hv huP hp) hsh
    have hdebt := (shadow_iff_active huP).mp hsh e hue hev
    have hmul := mul_le_mul_of_nonneg_left (show debt E u + 1 ≤ debt E e by omega)
      (Int.natCast_nonneg r)
    rw [mul_add, mul_one] at hmul
    have hle : φ u - (r : ℤ) * debt E u ≤ φ e - (r : ℤ) * debt E e := hmono hue.le
    have hhor := hstep e
    rw [he] at hhor
    simp only [hFlag, vFlag, mul_one, mul_zero, sub_zero] at hhor
    have hlo := (hb u).1
    have hhi := (hb (e+1)).2
    omega
  unfold vWeight
  apply Finset.sum_eq_zero
  intro v hv
  cases he : E v with
  | H _ => rfl
  | V g =>
    have hz : g = 0 := by
      by_contra h
      exact hn v (Finset.mem_Ico.mp hv).2 ⟨g, Nat.pos_of_ne_zero h, he⟩
    simp [vGrade, hz]

theorem directPlus_steep (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hsteep : r*m ≤ s) :
    directPlus m r s a b = 0 := by
  classical
  unfold directPlus weightedCount
  apply Finset.sum_eq_zero
  intro d _
  apply ite_eq_right
  intro ht
  let E := rawTrace (pathShape r s) d
  let φ := fun i => (coord r s i : ℤ)
  have hstep (i : ℕ) :
      φ (i+1) = φ i + (s : ℤ) * hFlag (E i) - (r : ℤ) * vFlag (E i) := by
    unfold E
    rw [raw_eq_representative]
    exact KroneckerDirectCoprimePosition.trace_coordinate_step hr hs rfl (representative d) i
  have hb (i : ℕ) : 0 ≤ φ i ∧ φ i < (r : ℤ) + s := by
    dsimp only [φ]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    exact_mod_cast coord_bound (by omega : 0 < r+s) i
  have hv := steep_vertical_zero hsteep (raw_grade_bound (pathShape r s) d)
    hstep hb ht.1 ht.2.2.2
  have hz : (a : ℤ) = 0 := ht.2.2.1.symm.trans hv
  omega

theorem coefficient_outside_sink {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hout : m*a < b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = 0 := by
  obtain ⟨r, s, hr, hs, hd⟩ := strict_frame ha hb hc
  have he : r*b = s*a + 1 := by
    exact_mod_cast (show (r : ℤ) * b = (s : ℤ) * a + 1 by omega)
  have hsteep : r*m ≤ s := by
    have hlow := Nat.mul_le_mul_left r (show m*a + 1 ≤ b from hout)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, he] at hlow
    by_contra h
    have hlt : s*a < r*m*a := mul_lt_mul_of_pos_right (lt_of_not_ge h) ha
    omega
  rw [counting_linear hm ha hb hc hr.le hs.le hd,
    directPlus_steep (ha.trans hr) (hb.trans hs) ha hsteep, Nat.cast_zero]

end BLMMRPrimitive
