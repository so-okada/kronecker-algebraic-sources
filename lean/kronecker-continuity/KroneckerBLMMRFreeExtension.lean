import KroneckerSourceGradingDictionary

/-!
# Free choice of grades outside the horizontal shadow

The compatibility predicate is the one in the production definition
`SourceTight`. Changing the free grades can change the total vertical grade
and the support predicate. The compatibility test itself is invariant.
-/

set_option autoImplicit false
namespace BLMMRPrimitive

open KroneckerStack KroneckerCompatibility KroneckerWeights
open KroneckerSourceCompatibility KroneckerSourceHorizontalShadow
open KroneckerSourceIntervalCounts KroneckerSourceGradingDictionary
open scoped BigOperators

/-- At a vertical index v this is membership in the horizontal shadow. -/
def covered (E : ℕ → Edge) (N v : ℕ) : Prop :=
  ∃ u, u < N ∧ PositiveH E u ∧ Shadow E u (lift N u v)

private def sameH (E F : ℕ → Edge) : Prop :=
  ∀ i, E i = F i ∨ (Vertical E i ∧ Vertical F i)

variable {E F : ℕ → Edge} {N : ℕ}

private theorem same_pos (h : sameH E F) (u : ℕ) : PositiveH E u ↔ PositiveH F u := by
  rcases h u with he | ⟨⟨_, he⟩, ⟨_, hf⟩⟩
  · simp only [PositiveH, he]
  · simp [PositiveH, he, hf]

private theorem same_shadow (h : sameH E F) (u v : ℕ) : Shadow E u v ↔ Shadow F u v := by
  have hv (i : ℕ) : Vertical E i ↔ Vertical F i := by
    rcases h i with he | ⟨ha,hb⟩
    · simp only [Vertical, he]
    · exact iff_of_true ha hb
  have hw (i : ℕ) : vFlag (E i) = vFlag (F i) ∧ hGrade (E i) = hGrade (F i) := by
    rcases h i with he | ⟨⟨_, he⟩, ⟨_, hf⟩⟩
    · simp [he]
    · simp [he, hf, vFlag, hGrade]
  have hf (i : ℕ) := (hw i).1
  have hg (i : ℕ) := (hw i).2
  simp only [Shadow, hv, HEquality, KroneckerSourceIntervalCounts.vCount, hWeight, hf, hg]

private theorem extend_cyclic (hp : ∀ i, E (i+N) = E i) (hp' : ∀ i, F (i+N) = F i)
    (h : sameH E F) (ha : ∀ i, i < N → covered E N i → E i = F i)
    (hc : Cyclic E N) : Cyclic F N := by
  intro u v hu hv huF hvF
  by_cases hw : SourceH F u (lift N u v)
  · exact Or.inl hw
  have hs := (same_shadow h u (lift N u v)).mpr ((shadow_iff_not_source _ _ _).mpr hw)
  have huE := (same_pos h u).mpr huF
  have he := ha v hv ⟨u, hu, huE, hs⟩
  have hvE : PositiveV E v := by simpa only [PositiveV, he] using hvF
  -- Every prefix of this shadow also has no earlier horizontal witness.
  have fixed (i : ℕ) (hui : u ≤ i) (hiv : i ≤ lift N u v) : E i = F i := by
    have hi : Shadow E u i := by
      intro e heu hei heV
      exact hs e heu (hei.trans_le hiv) heV
    by_cases hiN : i < N
    · exact ha i hiN ⟨u, hu, huE, by simpa only [lift, ite_eq_left hui] using hi⟩
    · have hsmall : i-N < u := by
        unfold lift at hiv
        split_ifs at hiv <;> omega
      have hback : i-N+N = i := by omega
      have heq := ha (i-N) (hsmall.trans hu) ⟨u, hu, huE, by
        simpa only [lift, ite_eq_right (not_le.mpr hsmall), hback] using hi⟩
      rw [← hback, hp, hp', heq]
  obtain ⟨e, hue, hev, hhor, heq⟩ := vertical_witness_on_shadow (hc u v hu hv huE hvE) hs
  refine Or.inr ⟨e, hue, hev, ?_, ?_⟩
  · simpa only [Horizontal, fixed e hue.le hev] using hhor
  · have eqsum (f : Edge → ℤ) :
        (∑ i ∈ Finset.Ico e (lift N u v + 1), f (E i)) =
          ∑ i ∈ Finset.Ico e (lift N u v + 1), f (F i) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
      rw [fixed i (hue.le.trans hl) (by omega)]
    unfold VEquality KroneckerSourceIntervalCounts.hCount vWeight at heq ⊢
    rwa [eqsum hFlag, eqsum vGrade] at heq

private theorem horizontal_agreement {m : ℕ} {shape : ℕ → Bool} {d d' : Grades m N}
    (agree : ∀ i : Fin N, shape i.val = true → d i = d' i) :
    sameH (rawTrace shape d) (rawTrace shape d') := by
  intro i
  by_cases hN : N = 0
  · subst N
    exact Or.inl rfl
  let j : Fin N := ⟨i%N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
  by_cases hs : shape (i%N) = true
  · have he := agree j hs
    dsimp only [j] at he
    exact Or.inl (by simp [rawTrace, hN, hs, he])
  · exact Or.inr (by simp [Vertical, rawTrace, hN, hs])

/-- Shadow membership depends only on horizontal grades. -/
theorem covered_congr {m : ℕ} {shape : ℕ → Bool} {d d' : Grades m N}
    (agree : ∀ i : Fin N, shape i.val = true → d i = d' i) (v : ℕ) :
    covered (rawTrace shape d) N v ↔ covered (rawTrace shape d') N v := by
  have h := horizontal_agreement agree
  simp only [covered, same_pos h, same_shadow h]

/-- Fix the horizontal grades and all grades in their shadow. The other
vertical grades may be chosen independently, including at a cyclic cut. -/
theorem free_extension {m : ℕ} {shape : ℕ → Bool} {d d' : Grades m N}
    (agree : ∀ i : Fin N, (shape i.val = true ∨ covered (rawTrace shape d) N i.val) →
      d i = d' i) :
    Cyclic (rawTrace shape d) N ↔ Cyclic (rawTrace shape d') N := by
  have per (g : Grades m N) (i : ℕ) : rawTrace shape g (i+N) = rawTrace shape g i := by
    rw [raw_eq_representative]
    exact trace_periodic _ _ _
  have h := horizontal_agreement (shape := shape) (d := d) (d' := d')
    (fun i hi => agree i (Or.inl hi))
  have ha (i : ℕ) (hi : i < N) (hc : covered (rawTrace shape d) N i) :
      rawTrace shape d i = rawTrace shape d' i := by
    rw [raw_before shape d i hi, raw_before shape d' i hi, agree ⟨i,hi⟩ (Or.inr hc)]
  refine ⟨extend_cyclic (per d) (per d') h ha, extend_cyclic (per d') (per d) ?_ ?_⟩
  · intro i
    rcases h i with he | hv
    · exact Or.inl he.symm
    · exact Or.inr ⟨hv.2, hv.1⟩
  · rintro i hi ⟨u, hu, hp, hs⟩
    exact (ha i hi ⟨u, hu, (same_pos h u).mpr hp, (same_shadow h u _).mpr hs⟩).symm

end BLMMRPrimitive
