import KroneckerBLMMRFlagExtreme
import KroneckerBLMMRFlagStability

/-!
# Realizing integral label weights by flag steps

Fix a common terminal weight below all the label weights. Insert labels
from the largest index downwards. Each new coefficient is the difference
between the current weight and the next weight on the same arm, or the
terminal weight when the arm has no subsequent label.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

private def tailWeight (c : ℤ) (L : Finset Label) (a : Label → ℤ) (j : Label) : ℤ :=
  c + ∑ i ∈ L, if j.1 = i.1 ∧ j.2 ≤ i.2 then a i else 0

private theorem step_coefficients (L : Finset Label) (z : Label → ℤ) (c gap : ℤ)
    (hz : ∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i.2 < j.2 → z j + gap ≤ z i)
    (hc : ∀ j ∈ L, c + gap ≤ z j) :
    ∃ a : Label → ℤ, (∀ i ∈ L, gap ≤ a i) ∧ ∀ j ∈ L, tailWeight c L a j = z j := by
  revert hz hc
  refine Finset.strongInductionOn L ?_
  intro U ih hu hlow
  by_cases hempty : U = ∅
  · subst U
    exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image U (fun j => j.2)
    (Finset.ne_empty_iff_nonempty.mp hempty)
  let R := U.erase i
  have hsub : R ⊆ U := Finset.erase_subset _ _
  have hn : i ∉ R := Finset.notMem_erase _ _
  have hlt (j : Label) (hj : j ∈ R) (he : i.1 = j.1) : i.2 < j.2 := by
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    exact lt_of_le_of_ne (hmin j (hsub hj)) (fun e => hne (Prod.ext he.symm e.symm))
  obtain ⟨a, ha, hs⟩ := ih R (Finset.erase_ssubset hi)
    (fun j hj k hk => hu j (hsub hj) k (hsub hk)) (fun j hj => hlow j (hsub hj))
  have hle : tailWeight c R a i + gap ≤ z i := by
    let F := R.filter (fun j => i.1 = j.1)
    by_cases hf : F.Nonempty
    · obtain ⟨j, hj, hnext⟩ := Finset.exists_min_image F (fun k => k.2) hf
      obtain ⟨hjR, hij⟩ := Finset.mem_filter.mp hj
      have he : tailWeight c R a i = tailWeight c R a j := by
        unfold tailWeight
        apply congrArg (c + ·)
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hik : i.1 = k.1
        · have hjk : j.2 ≤ k.2 := hnext k (Finset.mem_filter.mpr ⟨hk, hik⟩)
          rw [ite_eq_left (And.intro hik (hlt k hk hik).le),
            ite_eq_left (And.intro (hij.symm.trans hik) hjk)]
        · have hjk : j.1 ≠ k.1 := fun heq => hik (hij.trans heq)
          simp [hik, hjk]
      rw [he, hs j hjR]
      exact hu i hi j (hsub hjR) hij (hlt j hjR hij)
    · have he : tailWeight c R a i = c := by
        unfold tailWeight
        rw [Finset.sum_eq_zero, add_zero]
        intro j hj
        exact ite_eq_right (fun h : i.1 = j.1 ∧ i.2 ≤ j.2 =>
          hf ⟨j, Finset.mem_filter.mpr ⟨hj, h.1⟩⟩)
      rw [he]
      exact hlow i hi
  let d := z i - tailWeight c R a i
  let b := fun j => if j = i then d else a j
  have hb : b i = d := by simp [b]
  have hb' (j : Label) (hj : j ∈ R) : b j = a j :=
    ite_eq_right (Finset.mem_erase.mp hj).1
  refine ⟨b, ?_, ?_⟩
  · intro j hj
    by_cases he : j = i
    · rw [he, hb]
      change gap ≤ z i - tailWeight c R a i
      omega
    · have hjR : j ∈ R := Finset.mem_erase.mpr ⟨he, hj⟩
      rw [hb' j hjR]
      exact ha j hjR
  · intro j hj
    have hsum : tailWeight c U b j = tailWeight c R a j +
        (if j.1 = i.1 ∧ j.2 ≤ i.2 then d else 0) := by
      have hreplace :
          (∑ k ∈ R, if j.1 = k.1 ∧ j.2 ≤ k.2 then b k else 0) =
           ∑ k ∈ R, if j.1 = k.1 ∧ j.2 ≤ k.2 then a k else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hb' k hk]
      have hU : U = insert i R := (Finset.insert_erase hi).symm
      unfold tailWeight
      rw [hU, Finset.sum_insert hn, hreplace, hb, ← add_assoc, add_right_comm]
    rw [hsum]
    by_cases he : j = i
    · subst j
      rw [ite_eq_left (show i.1 = i.1 ∧ i.2 ≤ i.2 from ⟨rfl, le_rfl⟩)]
      unfold d
      omega
    · have hjR : j ∈ R := Finset.mem_erase.mpr ⟨he, hj⟩
      have hno : ¬ (j.1 = i.1 ∧ j.2 ≤ i.2) :=
        fun h => (not_le_of_gt (hlt j hjR h.1.symm)) h.2
      rw [ite_eq_right hno, add_zero, hs j hjR]

private theorem bounded_coefficients (L : Finset Label) (z : Label → ℤ) (gap : ℤ)
    (hz : ∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i.2 < j.2 → z j + gap ≤ z i) :
    ∃ (c : ℤ) (a : Label → ℤ), (∀ i ∈ L, gap ≤ a i) ∧
      ∀ j ∈ L, tailWeight c L a j = z j := by
  have hlow : ∃ c : ℤ, ∀ j ∈ L, c + gap ≤ z j := by
    by_cases h : L = ∅
    · subst L
      exact ⟨0, by simp⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image L z (Finset.ne_empty_iff_nonempty.mp h)
    refine ⟨z k - gap, ?_⟩
    intro j hj
    rw [sub_add_cancel]
    exact hk j hj
  obtain ⟨c, hc⟩ := hlow
  exact ⟨c, step_coefficients L z c gap hz hc⟩

/-- Integer label weights weakly decreasing on each arm give a parameter
with nonnegative flag coefficients, including when an arm is empty. -/
theorem parameter_exists (L : Finset Label) (z : Label → ℤ)
    (hz : ∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i.2 < j.2 → z j ≤ z i) :
    ∃ θ : Parameter, ∀ j ∈ L, θ.terminal j.1 +
      ∑ i ∈ θ.steps, (if j.1 = i.1 ∧ j.2 ≤ i.2 then θ.coeff i else 0) = z j := by
  obtain ⟨c, a, ha, hs⟩ := bounded_coefficients L z 0 (by simpa using hz)
  exact ⟨⟨L, fun _ => c, a, ha⟩, hs⟩

/-- Strict decrease permits a positive coefficient at every step, including
the last label on each arm, by lowering the common terminal weight. -/
theorem strict_parameter_exists (L : Finset Label) (z : Label → ℤ)
    (hz : ∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i.2 < j.2 → z j < z i) :
    ∃ θ : Parameter, θ.steps = L ∧ (∀ i ∈ θ.steps, 0 < θ.coeff i) ∧
      ∀ j ∈ L, θ.terminal j.1 +
        ∑ i ∈ θ.steps, (if j.1 = i.1 ∧ j.2 ≤ i.2 then θ.coeff i else 0) = z j := by
  have hgap : ∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i.2 < j.2 → z j + 1 ≤ z i := by
    intro i hi j hj ht hlt
    have h := hz i hi j hj ht hlt
    omega
  obtain ⟨c, a, ha, hs⟩ := bounded_coefficients L z 1 hgap
  have hp (i : Label) (hi : i ∈ L) : 0 < a i := lt_of_lt_of_le zero_lt_one (ha i hi)
  exact ⟨⟨L, fun _ => c, a, fun i hi => (hp i hi).le⟩, rfl, hp, hs⟩

end BLMMRPrimitive.Flags
