import KroneckerRWGradingDimensions

/-! Taking the leading homogeneous components of a subspace preserves
its dimension. The filtration is indexed by all integers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TorusLocalization.Grading
open Module KroneckerFiniteQuiverHom
attribute [local instance] Classical.decEq Classical.propDecidable
variable {V A : Type} {s t : A → V} {d : V → ℕ}
    {R : Representation s t d} {w : A → ℤ} (G : Grading R w)

def below (v : V) (n : ℤ) : Submodule ℂ (Space (d v)) :=
  ⨆ j, ⨆ (_ : j < n), G.part v j

theorem below_arrow (e : A) (n : ℤ) (x : Space (d (s e))) (hx : x ∈ G.below (s e) n) :
    R.arrow e x ∈ G.below (t e) (n+w e) := by
  have h : G.below (s e) n ≤ (G.below (t e) (n+w e)).comap (R.arrow e) := by
    refine iSup₂_le fun j hj y hy => ?_
    have hle : G.part (t e) (j+w e) ≤ G.below (t e) (n+w e) :=
      le_iSup₂_of_le (j+w e) (by omega) le_rfl
    exact hle (G.homogeneous e j y hy)
  exact h hx

theorem below_step (v : V) (n : ℤ) :
    G.below v (n+1) = G.below v n ⊔ G.part v n := by
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    rcases lt_or_eq_of_le (show j ≤ n by omega) with h | rfl
    · exact le_trans (le_iSup₂_of_le j h le_rfl : G.part v j ≤ G.below v n) le_sup_left
    · exact le_sup_right
  · exact sup_le (iSup₂_le fun j hj => le_iSup₂_of_le j (by omega) le_rfl)
      (le_iSup₂_of_le n (by omega) le_rfl)

def leading (v : V) (U : Submodule ℂ (Space (d v))) (n : ℤ) : Submodule ℂ (Space (d v)) :=
  G.part v n ⊓ (U ⊔ G.below v n)

theorem rank_step (v : V) (U : Submodule ℂ (Space (d v))) (n : ℤ) :
    finrank ℂ (U ⊓ G.below v (n+1) : Submodule ℂ (Space (d v))) =
      finrank ℂ (U ⊓ G.below v n : Submodule ℂ (Space (d v))) + finrank ℂ (G.leading v U n) := by
  have hd : Disjoint (G.part v n) (G.below v n) :=
    (G.independent v n).mono_right (iSup₂_le fun j hj => le_iSup₂_of_le j hj.ne le_rfl)
  have h₀ := Submodule.finrank_sup_add_finrank_inf_eq (G.part v n) (G.below v n)
  rw [hd.eq_bot, finrank_bot, sup_comm] at h₀
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq U (G.below v n)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (G.part v n) (U ⊔ G.below v n)
  rw [sup_comm (G.part v n), sup_assoc] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq U (G.below v (n+1))
  rw [G.below_step] at h₃ ⊢
  unfold leading
  omega

variable [Fintype V]

theorem rank_leading (v : V) (U : Submodule ℂ (Space (d v))) :
    ∑ n ∈ G.degrees, finrank ℂ (G.leading v U n) = finrank ℂ U := by
  obtain ⟨lo,hlo⟩ := G.degrees.finite_toSet.bddBelow
  obtain ⟨hi,hhi⟩ := G.degrees.finite_toSet.bddAbove
  have hzero : G.below v lo = ⊥ := by
    apply bot_unique
    refine iSup₂_le fun j hj => ?_
    apply le_of_eq
    by_contra h
    exact hj.not_ge (hlo (G.occupied v j h))
  have hsum (k : ℕ) :
      ∑ n ∈ G.degrees with n < lo + k, finrank ℂ (G.leading v U n) =
        finrank ℂ (U ⊓ G.below v (lo+k) : Submodule ℂ (Space (d v))) := by
    induction k with
    | zero =>
      have hem : G.degrees.filter (fun i => i < lo) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h => h.2.not_ge (hlo h.1)
      rw [Nat.cast_zero, add_zero, hzero, inf_bot_eq, finrank_bot, hem, Finset.sum_empty]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, G.rank_step, ← ih]
      by_cases h : lo+k ∈ G.degrees
      · have he : G.degrees.filter (fun i => i < lo+k+1) =
            insert (lo+k) (G.degrees.filter fun i => i < lo+k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hi : i = lo+k
          · subst i
            simp [h]
          · simp only [hi, false_or, show i < lo+k+1 ↔ i < lo+k by omega]
        rw [he,Finset.sum_insert (by simp),add_comm]
      · have he : G.degrees.filter (fun i => i < lo+k+1) =
            G.degrees.filter (fun i => i < lo+k) := by
          ext i
          simp only [Finset.mem_filter]
          by_cases hi : i = lo+k
          · subst i
            simp [h]
          · rw [show i < lo+k+1 ↔ i < lo+k by omega]
        have hz : G.part v (lo+k) = ⊥ := by
          by_contra hn
          exact h (G.occupied _ _ hn)
        rw [he, show G.leading v U (lo+k) = ⊥ by rw [leading, hz,bot_inf_eq], finrank_bot, add_zero]
  let k := (hi+1-lo).toNat
  have hb : hi < lo + k := by unfold k; omega
  have hf : G.degrees.filter (fun i => i < lo+k) = G.degrees :=
    Finset.filter_eq_self.mpr (fun _ h => lt_of_le_of_lt (hhi h) hb)
  have ht : G.below v (lo+k) = ⊤ := by
    apply top_unique
    rw [← G.total_degrees v]
    exact iSup_le fun j => le_iSup₂_of_le j.val (lt_of_le_of_lt (hhi j.property) hb) le_rfl
  have h := hsum k
  rw [hf, ht, inf_top_eq] at h
  exact h

end TorusLocalization.Grading
