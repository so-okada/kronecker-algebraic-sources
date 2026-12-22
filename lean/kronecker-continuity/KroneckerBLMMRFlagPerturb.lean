import KroneckerPublishedModuli

/-!
# Integral perturbation at a vertex of dimension one

If the total dimension is N, multiply the weight by N+1 and then add
one at every vertex and subtract N at the distinguished vertex. The
correction on a proper nonzero dimension vector is nonzero and has
absolute value less than N. Strict comparisons keep their sign.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerPublishedModuli

private theorem total_strict {V : Type} [Fintype V] {e d : V → ℕ}
    (he : e ≤ d) (hne : e ≠ d) : (∑ v, (e v : ℤ)) < ∑ v, (d v : ℤ) := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum (fun i _ => by exact_mod_cast he i)
    ⟨v,Finset.mem_univ _,by exact_mod_cast (lt_of_le_of_ne (he v) hv)⟩

theorem perturb (D : Datum) (hb : Balanced D) (u : D.V) (hu : D.dimension u = 1) :
    ∃ w : D.V → ℤ, Balanced { D with weight := w } ∧ Indivisible { D with weight := w } ∧
      ∀ e : D.V → ℕ, e ≤ D.dimension →
        ((∑ v, D.weight v * (e v : ℤ)) < 0 → (∑ v, w v * (e v : ℤ)) < 0) ∧
        ((∑ v, w v * (e v : ℤ)) < 0 → (∑ v, D.weight v * (e v : ℤ)) ≤ 0) := by
  classical
  let N : ℤ := ∑ v, (D.dimension v : ℤ)
  let w : D.V → ℤ := fun v => (N+1) * D.weight v + 1 - if v = u then N else 0
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hw (e : D.V → ℕ) :
      (∑ v, w v * (e v : ℤ)) = (N+1) * (∑ v, D.weight v * (e v : ℤ)) +
        (∑ v, (e v : ℤ)) - N * (e u : ℤ) := by
    simp only [w,sub_mul,add_mul,mul_assoc,one_mul,ite_mul,zero_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    simp
  have bounds (e : D.V → ℕ) (he : e ≤ D.dimension) :
      0 ≤ (∑ v, (e v : ℤ)) ∧ (∑ v, (e v : ℤ)) ≤ N ∧
        (N * (e u : ℤ) = 0 ∨ N * (e u : ℤ) = N) := by
    refine ⟨Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _),
      Finset.sum_le_sum (fun v _ => by exact_mod_cast he v),?_⟩
    have heu : e u ≤ 1 := le_trans (he u) hu.le
    rcases lt_or_eq_of_le heu with h | h
    · have h0 : e u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      exact Or.inl (by rw [h0,Nat.cast_zero,mul_zero])
    · exact Or.inr (by rw [h,Nat.cast_one,mul_one])
  have sign (e : D.V → ℕ) (he : e ≤ D.dimension) :
      ((∑ v, D.weight v * (e v : ℤ)) < 0 → (∑ v, w v * (e v : ℤ)) < 0) ∧
      (0 < (∑ v, D.weight v * (e v : ℤ)) → 0 < (∑ v, w v * (e v : ℤ))) := by
    rw [hw]
    obtain ⟨h₀,h₁,h₂⟩ := bounds e he
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left
        (show (∑ v, D.weight v * (e v : ℤ)) ≤ -1 by omega) (show 0 ≤ N+1 by omega)
      rcases h₂ with h₂ | h₂ <;> linarith
    · intro h
      have hm := mul_le_mul_of_nonneg_left
        (show 1 ≤ (∑ v, D.weight v * (e v : ℤ)) by omega) (show 0 ≤ N+1 by omega)
      rcases h₂ with h₂ | h₂ <;> linarith
  refine ⟨w,?_,?_,?_⟩
  · change (∑ v, w v * (D.dimension v : ℤ)) = 0
    unfold KroneckerPublishedModuli.Balanced at hb
    rw [hw,hb,hu]
    simp [N]
  · intro e he hz
    change (∑ v, w v * (e v : ℤ)) = 0 at hz
    by_cases h₀ : e = 0
    · exact Or.inl h₀
    by_cases h₁ : e = D.dimension
    · exact Or.inr h₁
    have hp : 0 < ∑ v, (e v : ℤ) := by
      simpa using total_strict (e := (0 : D.V → ℕ)) (d := e)
        (fun _ => Nat.zero_le _) (Ne.symm h₀)
    have hl : (∑ v, (e v : ℤ)) < N := total_strict he h₁
    rcases lt_trichotomy (∑ v, D.weight v * (e v : ℤ)) 0 with h | h | h
    · exact False.elim (((sign e he).1 h).ne hz)
    · rw [hw,h,mul_zero,zero_add] at hz
      have eq : (∑ v, (e v : ℤ)) = N * (e u : ℤ) := sub_eq_zero.mp hz
      rcases (bounds e he).2.2 with h₂ | h₂
      · exact False.elim (hp.ne' (eq.trans h₂))
      · exact False.elim (hl.ne (eq.trans h₂))
    · exact False.elim (((sign e he).2 h).ne hz.symm)
  · intro e he
    exact ⟨(sign e he).1,fun h => le_of_not_gt (fun hp => (not_lt_of_ge h.le) ((sign e he).2 hp))⟩

end BLMMRPrimitive.Flags
end
