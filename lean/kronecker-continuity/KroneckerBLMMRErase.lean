import KroneckerBLMMRShadowSize
import KroneckerBLMMRFill

/-!
# Erasing free grades

The set of free vertical positions depends on horizontal grades alone.
Consequently each fiber of erasure is described by a fixed set of positions,
even though different fibers can use different sets.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
namespace Erasure

open KroneckerWeights KroneckerCompatibility KroneckerSourcePartitions
open KroneckerSourceCompatibility KroneckerSourceGradingDictionary
open KroneckerSourceHorizontalShadow KroneckerSourceIntervalCounts
open scoped BigOperators Classical

variable {m N : ℕ} {shape : ℕ → Bool} {c d : Grades m N}

def hsum (shape : ℕ → Bool) (d : Grades m N) : ℕ :=
  hTotal shape (fun i => (d i).val)

def vsum (shape : ℕ → Bool) (d : Grades m N) : ℕ :=
  vTotal shape (fun i => (d i).val)

def good (shape : ℕ → Bool) (q : ℕ) (d : Grades m N) : Prop :=
  Cyclic (rawTrace shape d) N ∧ hsum shape d = q

def fixedGrades (shape : ℕ → Bool) (d : Grades m N) : Prop :=
  ∀ i ∈ freeSet shape d, d i = 0

def erase (shape : ℕ → Bool) (d : Grades m N) : Grades m N :=
  eraseGrades (freeSet shape d) d

theorem mem_free (shape : ℕ → Bool) (d : Grades m N) (i : Fin N) :
    i ∈ freeSet shape d ↔
      shape i.val = false ∧ ¬ covered (rawTrace shape d) N i.val := by
  simp [freeSet]

theorem free_congr (agree : ∀ i : Fin N, shape i.val = true → d i = c i) :
    freeSet shape d = freeSet shape c := by
  ext i
  rw [mem_free, mem_free, covered_congr agree]

theorem erase_horizontal (shape : ℕ → Bool) (d : Grades m N) (i : Fin N)
    (hi : shape i.val = true) : erase shape d i = d i := by
  have h : i ∉ freeSet shape d := by simp [mem_free, hi]
  simp [erase, eraseGrades, h]

theorem free_erase (shape : ℕ → Bool) (d : Grades m N) :
    freeSet shape (erase shape d) = freeSet shape d :=
  free_congr (erase_horizontal shape d)

theorem fixed_erase (shape : ℕ → Bool) (d : Grades m N) :
    fixedGrades shape (erase shape d) := by
  unfold fixedGrades
  rw [free_erase]
  intro i hi
  simp [erase, eraseGrades, hi]

theorem fiber_iff (shape : ℕ → Bool) (d c : Grades m N) :
    erase shape d = c ↔ eraseGrades (freeSet shape c) d = c := by
  constructor
  · intro h
    subst c
    rw [free_erase]; rfl
  · intro h
    have he : freeSet shape d = freeSet shape c := by
      apply free_congr
      intro i hi
      have hn : i ∉ freeSet shape c := by simp [mem_free, hi]
      simpa only [eraseGrades, ite_eq_right hn] using congrFun h i
    unfold erase
    rw [he]
    exact h

theorem good_erase (shape : ℕ → Bool) (q : ℕ) (d : Grades m N) :
    good shape q (erase shape d) ↔ good shape q d := by
  have hc : Cyclic (rawTrace shape d) N ↔ Cyclic (rawTrace shape (erase shape d)) N := by
    apply free_extension
    intro i hi
    have hn : i ∉ freeSet shape d := by
      rw [mem_free]
      rcases hi with h | h
      · simp [h]
      · exact fun ht => ht.2 h
    simp [erase, eraseGrades, hn]
  have ht : hsum shape (erase shape d) = hsum shape d := by
    unfold hsum hTotal
    apply Finset.sum_congr rfl
    intro i _
    cases hi : shape i.val with
    | false => simp [hTerm, hi]
    | true => simp [hTerm, hi, erase_horizontal shape d i hi]
  unfold good
  rw [ht, hc]

theorem vertical_split (shape : ℕ → Bool) (d : Grades m N) :
    vsum shape d = vsum shape (erase shape d) +
      ∑ i ∈ freeSet shape d, (d i).val := by
  have hs : (∑ i ∈ freeSet shape d, (d i).val) =
      ∑ i : Fin N, if i ∈ freeSet shape d then (d i).val else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hs]
  unfold vsum vTotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ freeSet shape d
  · have hv := ((mem_free shape d i).mp hi).1
    simp [vTerm, erase, eraseGrades, hi, hv]
  · simp [vTerm, erase, eraseGrades, hi]

theorem support_iff (shape : ℕ → Bool) (d : Grades m N) :
    Support (rawTrace shape d) N ↔ fixedGrades shape d := by
  constructor
  · intro h i hi
    obtain ⟨hv, hn⟩ := (mem_free shape d i).mp hi
    apply Fin.ext
    change (d i).val = 0
    by_contra hne
    have hp : PositiveV (rawTrace shape d) i.val := by
      refine ⟨(d i).val, Nat.pos_of_ne_zero hne, ?_⟩
      rw [raw_before shape d i.val i.isLt]
      simp [hv]
    exact hn (h i.val i.isLt hp)
  · intro h v hv hp
    change covered (rawTrace shape d) N v
    by_contra hn
    obtain ⟨k, hk, he⟩ := hp
    rw [raw_before shape d v hv] at he
    cases hshape : shape v with
    | true => simp [hshape] at he
    | false =>
      have hi : (⟨v,hv⟩ : Fin N) ∈ freeSet shape d :=
        (mem_free shape d _).mpr ⟨hshape, hn⟩
      have hz := h ⟨v,hv⟩ hi
      simp [hshape, hz] at he
      omega

theorem tight_iff (shape : ℕ → Bool) (p q : ℕ) (d : Grades m N) :
    SourceTight shape p q d ↔
      (good shape q d ∧ fixedGrades shape d) ∧ vsum shape d = p := by
  have hh : (hsum shape d : ℤ) = hWeight (rawTrace shape d) 0 N :=
    horizontal_total_cast shape (fun i => (d i).val)
  have hv : (vsum shape d : ℤ) = vWeight (rawTrace shape d) 0 N :=
    vertical_total_cast shape (fun i => (d i).val)
  rw [SourceTight, ← hh, ← hv, support_iff, good]
  simp only [Nat.cast_inj]
  tauto

end Erasure
end BLMMRPrimitive
end
