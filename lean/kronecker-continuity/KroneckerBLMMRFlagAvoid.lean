import KroneckerBLMMRFlagLift

/-!
# Avoiding finitely many rational hyperplanes

At each step a witness for one linear form supplies a direction of
perturbation. A common rational bound on the step size keeps all the
nonzero values already obtained and preserves the strict inequalities.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem small_perturbation (F : Finset ((Label → ℚ) →ₗ[ℚ] ℚ))
    (v w : Label → ℚ) (hv : ∀ f ∈ F, f v ≠ 0) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, 0 < t → t < ε → ∀ f ∈ F, |t * f w| < |f v| := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert f F _ ih =>
    obtain ⟨ε, hε, he⟩ := ih (fun g hg => hv g (Finset.mem_insert_of_mem hg))
    have hd : 0 < |f w| + 1 := by positivity
    have hf : 0 < |f v| := abs_pos.mpr (hv f (Finset.mem_insert_self _ _))
    refine ⟨min ε (|f v| / (|f w| + 1)), lt_min hε (div_pos hf hd), ?_⟩
    intro t ht hte g hg
    rcases Finset.mem_insert.mp hg with heq | hg'
    · rw [heq, abs_mul, abs_of_pos ht]
      have hlt := (lt_div_iff₀ hd).mp (hte.trans_le (min_le_right _ _))
      linarith only [hlt, ht]
    · exact he t ht (hte.trans_le (min_le_left _ _)) g hg'

/-- Choose rational weights off the specified hyperplanes inside any
nonempty region defined by finitely many strict linear inequalities. -/
theorem avoid_finite (D : Finset ((Label → ℚ) →ₗ[ℚ] ℚ))
    (hD : ∀ f ∈ D, ∃ v, f v ≠ 0)
    (P : Finset ((Label → ℚ) →ₗ[ℚ] ℚ)) (v₀ : Label → ℚ)
    (hP : ∀ f ∈ P, 0 < f v₀) :
    ∃ v : Label → ℚ, (∀ f ∈ D, f v ≠ 0) ∧ (∀ f ∈ P, 0 < f v) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨v₀, by simp, hP⟩
  | @insert f D _ ih =>
    obtain ⟨v, hv, hp⟩ := ih (fun g hg => hD g (Finset.mem_insert_of_mem hg))
    by_cases hf : f v = 0
    · obtain ⟨w, hw⟩ := hD f (Finset.mem_insert_self _ _)
      have hall : ∀ g ∈ D ∪ P, g v ≠ 0 := by
        intro g hg
        rcases Finset.mem_union.mp hg with hg | hg
        · exact hv g hg
        · exact (hp g hg).ne'
      obtain ⟨ε, hε, he⟩ := small_perturbation (D ∪ P) v w hall
      obtain ⟨t, ht, ht'⟩ := exists_between hε
      have shift (g : (Label → ℚ) →ₗ[ℚ] ℚ) :
          g (v + t • w) = g v + t * g w := by
        rw [map_add, map_smul, smul_eq_mul]
      refine ⟨v + t • w, ?_, ?_⟩
      · intro g hg
        rw [shift]
        rcases Finset.mem_insert.mp hg with heq | hg'
        · rw [heq, hf, zero_add]
          exact mul_ne_zero ht.ne' hw
        · have hlt := he t ht ht' g (Finset.mem_union.mpr (.inl hg'))
          intro hz
          have hneg : t * g w = -(g v) := by linarith only [hz]
          rw [hneg, abs_neg] at hlt
          exact lt_irrefl _ hlt
      · intro g hg
        rw [shift]
        have hlt := he t ht ht' g (Finset.mem_union.mpr (.inr hg))
        rw [abs_of_pos (hp g hg)] at hlt
        linarith only [(abs_lt.mp hlt).1]
    · refine ⟨v, ?_, hp⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with heq | hg'
      · exact heq.symm ▸ hf
      · exact hv g hg'

end BLMMRPrimitive.Flags
