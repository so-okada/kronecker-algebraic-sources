import KroneckerBLMMRFlagAffine

/-!
# Linear forms for the exceptional weights

For a disjoint pair ordered by increasing rate, the signs of the
crossing time on the coordinate functions recover the two supports.
Hence distinct ordered pairs give distinct linear forms.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

def meanForm (S : Finset Label) : (Label → ℚ) →ₗ[ℚ] ℚ where
  toFun w := mean w S
  map_add' u v := by
    simp only [mean, Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' a u := by
    simp only [mean, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, mul_div_assoc]

def gapForm (S T : Finset Label) : (Label → ℚ) →ₗ[ℚ] ℚ := meanForm S - meanForm T

def timeForm (S T : Finset Label) : (Label → ℚ) →ₗ[ℚ] ℚ :=
  (rate T - rate S)⁻¹ • gapForm S T

theorem gapForm_apply (S T : Finset Label) (w : Label → ℚ) :
    gapForm S T w = mean w S - mean w T := rfl

theorem timeForm_apply (S T : Finset Label) (w : Label → ℚ) :
    timeForm S T w = (mean w S - mean w T) / (rate T - rate S) := by
  rw [timeForm, LinearMap.smul_apply, smul_eq_mul, gapForm_apply, div_eq_mul_inv, mul_comm]

private def point (i j : Label) : ℚ := if j = i then 1 else 0

private theorem point_pos {S : Finset Label} {i : Label} (hi : i ∈ S) :
    0 < mean (point i) S := by
  have h : (0 : ℚ) < S.card := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
  unfold mean
  apply div_pos _ h
  simp [point, hi]

private theorem point_zero {S : Finset Label} {i : Label} (hi : i ∉ S) :
    mean (point i) S = 0 := by
  simp [mean, point, hi]

private theorem gap_pos_iff {S T : Finset Label} (hd : Disjoint S T) (i : Label) :
    0 < gapForm S T (point i) ↔ i ∈ S := by
  rw [gapForm_apply, sub_pos]
  constructor
  · intro h
    by_contra hs
    rw [point_zero hs] at h
    by_cases ht : i ∈ T
    · exact lt_asymm (point_pos ht) h
    · exact h.ne (point_zero ht)
  · intro hs
    rw [point_zero (Finset.disjoint_left.mp hd hs)]
    exact point_pos hs

theorem gap_nonzero {S T : Finset Label} (hs : S.Nonempty) (hd : Disjoint S T) :
    ∃ v, gapForm S T v ≠ 0 := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨point i, ((gap_pos_iff hd i).mpr hi).ne'⟩

private theorem time_pos_iff {S T : Finset Label} (hd : Disjoint S T)
    (hr : rate S < rate T) (i : Label) : 0 < timeForm S T (point i) ↔ i ∈ S := by
  rw [timeForm_apply, lt_div_iff₀ (sub_pos.mpr hr), zero_mul, ← gapForm_apply]
  exact gap_pos_iff hd i

private theorem time_neg_iff {S T : Finset Label} (hd : Disjoint S T)
    (hr : rate S < rate T) (i : Label) : timeForm S T (point i) < 0 ↔ i ∈ T := by
  rw [timeForm_apply, div_lt_iff₀ (sub_pos.mpr hr), zero_mul, sub_neg]
  simpa only [gapForm_apply, sub_pos] using gap_pos_iff hd.symm i

theorem time_ne {S T A B : Finset Label} (hd : Disjoint S T) (hd' : Disjoint A B)
    (hr : rate S < rate T) (hr' : rate A < rate B) (hne : (S,T) ≠ (A,B)) :
    ∃ v, (timeForm S T - timeForm A B) v ≠ 0 := by
  by_contra hn
  have he (i : Label) : timeForm S T (point i) = timeForm A B (point i) := by
    by_contra hi
    exact hn ⟨point i, sub_ne_zero.mpr hi⟩
  apply hne
  have hs : S = A := by
    ext i
    rw [← time_pos_iff hd hr i, ← time_pos_iff hd' hr' i, he i]
  have ht : T = B := by
    ext i
    rw [← time_neg_iff hd hr i, ← time_neg_iff hd' hr' i, he i]
  rw [hs, ht]

end BLMMRPrimitive.Flags
