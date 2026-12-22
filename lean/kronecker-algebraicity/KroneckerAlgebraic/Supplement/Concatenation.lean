import KroneckerAlgebraic.PrecursorDetails

/-! Lemma 3.21 of `kronecker-algebraic.tex`. The prefix proof uses the
height characterization from KroneckerPrecursorHeight. The full map is
the one constructed by PrecursorDetails.concatenation_precursors. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Supplement
open KroneckerStack KroneckerPredecessor KroneckerPaperTraceBridge
open KroneckerCompatibility (debt debt_step)

variable {q r : ℕ} {U B V : ℕ → Edge}

/-- Lemma 3.21, Claims 1(a) and 1(b). Only the first factor needs a map.
Validity is required through boundary q, including the q-th occurrence. -/
theorem concatenation_prefix {u : Fin q → Fin q}
    (hu : ValidThrough (sample U q) u q) (hU : ∀ i < q, V i = U i) (r : ℕ) :
    ∃ p : Fin (q+r) → Fin (q+r), ValidThrough (sample V (q+r)) p q ∧
      ∀ i : Fin q, ¬ IsHorizontal (sample U q) i →
        (p ⟨i.val, by omega⟩).val = (u i).val := by
  let p : Fin (q+r) → Fin (q+r) := fun i =>
    if hi : i.val < q then ⟨(u ⟨i.val, hi⟩).val, by omega⟩ else i
  have he (t : ℕ) (ht : t ≤ q) : debt V t = debt U t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [debt_step, debt_step, ih (by omega), hU t ht]
  have heights (t : ℕ) (ht : t ≤ q) :
      hPrecHeight (sample V (q+r)) t = hPrecHeight (sample U q) t := by
    unfold hPrecHeight
    rw [prefix_total_debt V (by omega), prefix_total_debt U ht, he t ht]
  obtain ⟨hn, hg⟩ := (validThrough_iff_height _ _ le_rfl).mp hu
  refine ⟨p, (validThrough_iff_height _ _ (by omega)).mpr ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [heights t ht]
    exact hn t ht
  · intro i hi hv
    let j : Fin q := ⟨i.val, hi⟩
    have hj : ¬ IsHorizontal (sample U q) j := by
      simpa only [IsHorizontal, sample, hU i.val hi, j] using hv
    have eq : heightBoundaries (sample V (q+r)) i = heightBoundaries (sample U q) j := by
      ext t
      change (t ≤ i.val ∧ _ ≤ _) ↔ (t ≤ i.val ∧ _ ≤ _)
      apply and_congr_right
      intro ht
      rw [heights t (by omega), heights (i.val + 1) hi]
    rw [eq]
    simpa only [p, dite_eq_left hi, j] using hg j hi hj
  · intro i _
    simp [p, i.isLt]

private theorem load_copy {n l s : ℕ} {A : ℕ → Edge}
    {p : Fin n → Fin n} {u : Fin l → Fin l} (hs : s + l ≤ n)
    (hc : ∀ i < l, V (s+i) = A i)
    (hp : ∀ i : Fin l, ¬ IsHorizontal (sample A l) i →
      (p ⟨s+i.val, by omega⟩).val = s+(u i).val)
    (x : Fin l) (k : ℕ) (hk : k ≤ l) :
    load (sample V n) p (s+k) ⟨s+x.val, by omega⟩ =
      load (sample V n) p s ⟨s+x.val, by omega⟩ + load (sample A l) u k x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, load_succ _ _ (show s+k < n by omega), ih (by omega),
      load_succ _ _ (show k < l by omega), Nat.add_assoc]
    have hdir : IsHorizontal (sample V n) ⟨s+k, by omega⟩ ↔
        IsHorizontal (sample A l) ⟨k, hk⟩ := by simp only [IsHorizontal, sample, hc k hk]
    by_cases hv : IsHorizontal (sample A l) ⟨k, hk⟩
    · simp [hdir, hv]
    · have h := hp ⟨k, hk⟩ hv
      simp only [hdir, hv, not_false_eq_true, true_and, Fin.ext_iff, h, Nat.add_left_cancel_iff]

/-- Lemma 3.21, Claim 2, including (3.37). Both componentwise debt
identities hold for the same precursor map as the two index identities.
The subtractions are in the integers. -/
theorem concatenation_debts {u : Fin q → Fin q} {b : Fin r → Fin r}
    (hu : ValidThrough (sample U q) u q) (hb : ValidThrough (sample B r) b r)
    (hU : ∀ i < q, V i = U i) (hB : ∀ i < r, V (q+i) = B i) :
    ∃ p : Fin (q+r) → Fin (q+r), ValidThrough (sample V (q+r)) p (q+r) ∧
      (∀ i : Fin q, ¬ IsHorizontal (sample U q) i →
        (p ⟨i.val, by omega⟩).val = (u i).val) ∧
      (∀ i : Fin r, ¬ IsHorizontal (sample B r) i →
        (p ⟨q+i.val, by omega⟩).val = q+(b i).val) ∧
      (∀ x : Fin q, (V x.val).grade - (load (sample V (q+r)) p (q+r) ⟨x.val, by omega⟩ : ℤ) =
        (U x.val).grade - (load (sample U q) u q x : ℤ)) ∧
      (∀ x : Fin r, (V (q+x.val)).grade -
        (load (sample V (q+r)) p (q+r) ⟨q+x.val, by omega⟩ : ℤ) =
        (B x.val).grade - (load (sample B r) b r x : ℤ)) := by
  obtain ⟨p, hp, h₁, h₂⟩ := PrecursorDetails.concatenation_precursors hu hb hU hB
  refine ⟨p, hp, h₁, h₂, ?_, ?_⟩
  · intro x
    let y : Fin (q+r) := ⟨x.val, by omega⟩
    have first : load (sample V (q+r)) p q y = load (sample U q) u q x := by
      have h := load_copy (V := V) (A := U) (p := p) (u := u) (s := 0)
        (by omega) (by simpa only [zero_add] using hU)
        (by simpa only [zero_add] using h₁) x q le_rfl
      simpa [y] using h
    have last (t : ℕ) (ht : t ≤ r) : load (sample V (q+r)) p (q+t) y =
        load (sample U q) u q x := by
      induction t with
      | zero => exact first
      | succ t ih =>
        rw [← Nat.add_assoc, load_succ _ _ (show q+t < q+r by omega), ih (by omega)]
        have hn : ¬ (¬ IsHorizontal (sample V (q+r)) ⟨q+t, by omega⟩ ∧
            p ⟨q+t, by omega⟩ = y) := by
          rintro ⟨hv, hy⟩
          have hv' : ¬ IsHorizontal (sample B r) ⟨t, ht⟩ := by
            simpa only [IsHorizontal, sample, hB t ht] using hv
          have he := h₂ ⟨t, ht⟩ hv'
          rw [hy] at he
          change x.val = q + _ at he
          omega
        rw [ite_eq_right hn, Nat.add_zero]
    rw [hU x.val x.isLt, last r le_rfl]
  · intro x
    have hzero : load (sample V (q+r)) p q ⟨q+x.val, by omega⟩ = 0 := by
      have h := load_le_capacity (sample V (q+r)) p (show q ≤ q+r by omega)
        (valid_mono hp (by omega)) ⟨q+x.val, by omega⟩
      simpa [capacity] using h
    rw [hB x.val x.isLt, load_copy (s := q) le_rfl hB h₂ x r le_rfl,
      hzero, Nat.zero_add]

end KroneckerAlgebraic.Supplement
