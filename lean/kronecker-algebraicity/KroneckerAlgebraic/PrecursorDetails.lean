import KroneckerPrecursorHeight
import KroneckerGeometricRestrictionClaims
import KroneckerLatestPDFClaims
/-! Occurrence indices for precursors and node restrictions (Lemmas 2.8, 2.9, 2.12, 3.7, 3.21 and 3.23). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.PrecursorDetails
open KroneckerPredecessor

/-- Definition 2.7(2) and Lemma 2.8, Claim 1. For v.val = r - 1, the load counts
earlier vertical occurrences assigned to x. Only these earlier values of p matter. -/
def hPrecEIdxSet {n : ℕ} (U : Word n) (p : Fin n → Fin n) (v : Fin n) : Set (Fin n) :=
  {x | IsHorizontal U x ∧ x.val < v.val ∧ load U p v.val x < (U x).grade}

/-- Lemma 2.8, Claim 3(b), equation (2.11), for a prefix valid through v.
The occurrence p v represents the local edge of Definition 2.7(1).
When k = n, it also represents the value of the full map in Lemma 2.9. -/
theorem hPrecEIdxSet_greatest {n k : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hp : ValidThrough U p k) (v : Fin n) (hk : v.val < k) (hv : ¬ IsHorizontal U v) :
    IsGreatest (hPrecEIdxSet U p v) (p v) := by
  obtain ⟨hH, hlt, hcap, hmax⟩ := hp v hk hv
  refine ⟨⟨hH, hlt, hcap⟩, ?_⟩
  intro x hx
  exact hmax x hx.1 hx.2.1 hx.2.2

/-- Lemma 2.12. The node end index is the greatest assigned occurrence.
Occurrence indices are zero-based; adding one gives the manuscript index. -/
theorem nodeEnd_greatest {n : ℕ} (U : Word n) (p : Fin n → Fin n) (x : Fin n)
    (hx : IsHorizontal U x) (hs : load U p n x = (U x).grade)
    (hg : 0 < (U x).grade) :
    IsGreatest {v : Fin n | ¬ IsHorizontal U v ∧ p v = x}
      (nodeEnding U p x hx hs hg) := by
  have h := nodeEnding_spec U p x hx hs hg
  exact ⟨⟨h.end_vertical, h.end_assigned⟩, fun v hv => h.last_assigned v hv.1 hv.2⟩

/-- Lemma 3.7, Claims 1(a), 1(b), 2 and 3 in occurrence indices. For a node with first occurrence x and
last occurrence v, copying the interval into V subtracts x.val from each
vertical precursor index. In the manuscript x.val = s - 1.
The hypothesis `hV` expresses the restriction of the graded word in Definition 2.4, Item 3(b).
It requires no color function. -/
theorem node_restriction_precursors {n k : ℕ} {U : Word n} {p : Fin n → Fin n}
    {x v : Fin n} (hp : ValidThrough U p n) (hn : IsNode U p x v)
    (hk : k = restrictionLength x v) (V : Word k) (ι : Fin k → Fin n)
    (hi : ∀ i, (ι i).val = x.val + i.val) (hV : ∀ i, V i = U (ι i)) :
    ∃ q : Fin k → Fin k, ValidThrough V q k ∧
      ∀ i, ¬ IsHorizontal V i → (q i).val = (p (ι i)).val - x.val := by
  have hclosed : ClosedInterval U p x v := by
    intro w hw hwV
    exact (hn.internal_assignment hp hw hwV).2.1
  obtain ⟨q, hq, _, howner, _⟩ := closed_transport hclosed hp hk V ι hi hV
  refine ⟨q, hq, ?_⟩
  intro i hv
  rw [← howner i hv, hi]
  omega

section Concatenation
open KroneckerStack KroneckerPaperTraceBridge KroneckerShellTraceClaims
open KroneckerCompatibility (debt debt_step)

/-- Lemma 3.21, Claims 2(a)–(c), in occurrence indices. If the two factors
have h-precursors, their concatenation has one. The edge inclusions of
Definition 2.39 send the occurrences in Fin q and Fin r to offsets 0 and q.
Equations (3.35) and (3.36) apply only to vertical occurrences. -/
theorem concatenation_precursors {U B V : ℕ → Edge} {q r : ℕ}
    {u : Fin q → Fin q} {b : Fin r → Fin r}
    (hu : ValidThrough (sample U q) u q) (hb : ValidThrough (sample B r) b r)
    (hU : ∀ i < q, V i = U i) (hB : ∀ i < r, V (q + i) = B i) :
    ∃ p : Fin (q + r) → Fin (q + r), ValidThrough (sample V (q + r)) p (q + r) ∧
      (∀ i : Fin q, ¬ IsHorizontal (sample U q) i →
        (p ⟨i.val, by omega⟩).val = (u i).val) ∧
      (∀ i : Fin r, ¬ IsHorizontal (sample B r) i →
        (p ⟨q + i.val, by omega⟩).val = q + (b i).val) := by
  -- The signed height at the join is the initial height for the second factor.
  have left (k : ℕ) (hk : k ≤ q) : debt V k = debt U k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [debt_step V, debt_step U, hU k (by omega), ih (by omega)]
  have right (k : ℕ) (hk : k ≤ r) : debt V (q + k) = debt U q + debt B k := by
    induction k with
    | zero => rw [Nat.add_zero, left q le_rfl, show debt B 0 = 0 by rfl, add_zero]
    | succ k ih =>
      rw [← Nat.add_assoc, debt_step V, hB k (by omega), ih (by omega), debt_step B, add_assoc]
  have nonneg {E : ℕ → Edge} {n : ℕ} {f : Fin n → Fin n}
      (hf : ValidThrough (sample E n) f n) (k : ℕ) (hk : k ≤ n) : 0 ≤ debt E k := by
    rw [← prefix_total_debt E hk]
    exact ((validThrough_iff_height (sample E n) f (le_refl n)).mp hf).1 k hk
  have hex : ∃ p, ValidThrough (sample V (q + r)) p (q + r) := by
    apply prefix_inequalities_imply_valid
    intro k hk
    have h : 0 ≤ debt V k := by
      by_cases hq : k ≤ q
      · rw [left k hq]
        exact nonneg hu k hq
      · rw [← Nat.add_sub_of_le (show q ≤ k by omega), right (k - q) (by omega)]
        exact add_nonneg (nonneg hu q le_rfl) (nonneg hb (k - q) (by omega))
    rw [← prefix_total_debt V hk] at h
    omega
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, ?_, ?_⟩
  · intro i hi
    have hcopy : ∀ k < q, V (0 + k) = U k := by simpa only [zero_add] using hU
    simpa only [zero_add] using
      copied_precursor (r := 0) u p hu hp (show 0 + q ≤ q + r by omega) hcopy i hi
  · intro i hi
    exact copied_precursor (r := q) b p hb hp (le_refl (q + r)) hB i hi

end Concatenation

/-- Lemma 2.8, Claim 3(a), and Lemma 3.23, Claims 1--2. An earlier
horizontal occurrence with positive debt allows a valid prefix to extend
through the next occurrence while preserving every earlier value. -/
theorem extend_of_positive_debt {n k : ℕ} (U : Word n) (p : Fin n → Fin n)
    (hk : k < n) (hp : ValidThrough U p k)
    (hne : ∃ x : Fin n, x.val < k ∧ IsHorizontal U x ∧
      0 < (U x).grade - load U p k x) :
    ∃ q : Fin n → Fin n, ValidThrough U q (k + 1) ∧
      ∀ v : Fin n, v.val < k → q v = p v := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun x =>
    x.val < k ∧ IsHorizontal U x ∧ load U p k x < (U x).grade
  obtain ⟨x, hxlt, hxH, hxg⟩ := hne
  have hA : A.Nonempty := ⟨x, by simp [A, hxlt, hxH, show load U p k x < (U x).grade by omega]⟩
  let a : Fin n := A.max' hA
  have ham : a.val < k ∧ IsHorizontal U a ∧ load U p k a < (U a).grade := by
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using Finset.max'_mem A hA
  let q := Function.update p ⟨k, hk⟩ a
  have heq : ∀ v : Fin n, v.val < k → q v = p v := by
    intro v hv
    have hne : v ≠ ⟨k, hk⟩ := by intro h; have := congrArg Fin.val h; simp only at this; omega
    simp [q, Function.update_of_ne hne]
  have hprior : ValidThrough U q k := valid_congr hp (fun v hv _ => (heq v hv).symm)
  refine ⟨q, ?_, heq⟩
  intro v hv hV
  by_cases hlt : v.val < k
  · exact hprior v hlt hV
  · have he : v = ⟨k, hk⟩ := Fin.ext (by change v.val = k; omega)
    subst v
    have hqa : q ⟨k, hk⟩ = a := by simp [q]
    refine ⟨by simpa [hqa] using ham.2.1, by simpa [hqa] using ham.1, ?_, ?_⟩
    · change load U q k (q ⟨k, hk⟩) < (U (q ⟨k, hk⟩)).grade
      rw [hqa, show load U q k a = load U p k a from load_update U p hk a a le_rfl]
      exact ham.2.2
    · intro y hyH hylt hyg
      rw [hqa]
      have hyload : load U p k y < (U y).grade := by
        change load U q k y < (U y).grade at hyg
        rwa [show load U q k y = load U p k y from load_update U p hk a y le_rfl] at hyg
      exact Finset.le_max' A y (by simp [A, hyH, hylt, hyload])

/-- Lemma 3.23, Claim 3: the precursor of a vertical occurrence is the
maximum earlier horizontal occurrence with positive debt. -/
theorem vertical_precursor_greatest {n : ℕ} (U : Word n) (p : Fin n → Fin n)
    (hp : ValidThrough U p n) (v : Fin n) (hv : ¬ IsHorizontal U v) :
    IsGreatest {x : Fin n | IsHorizontal U x ∧ x.val < v.val ∧
      0 < (U x).grade - load U p v.val x} (p v) := by
  obtain ⟨hH, hlt, hcap, hmax⟩ := hp v v.isLt hv
  refine ⟨⟨hH, hlt, by omega⟩, ?_⟩
  intro x hx
  exact hmax x hx.1 hx.2.1 (by have := hx.2.2; omega)

/-- Lemma 3.23, Claim 4: the last vertical occurrence subtracts one from
its precursor's debt and leaves all other debts unchanged. -/
theorem vertical_debt_step {n : ℕ} (U : Word n) (p : Fin n → Fin n)
    (v x : Fin n) (hv : ¬ IsHorizontal U v) :
    (U x).grade - load U p (v.val + 1) x =
      if p v = x then (U x).grade - load U p v.val x - 1
      else (U x).grade - load U p v.val x := by
  classical
  rw [load_succ U p v.isLt x]
  by_cases h : p v = x <;> simp [hv, h, Nat.sub_sub]

/-- Integer form of the debt update. -/
theorem vertical_debt_step_int {n : ℕ} (U : Word n) (p : Fin n → Fin n)
    (v x : Fin n) (hv : ¬ IsHorizontal U v) :
    ((U x).grade : ℤ) - (load U p (v.val + 1) x : ℤ) =
      if p v = x then ((U x).grade : ℤ) - (load U p v.val x : ℤ) - 1
      else ((U x).grade : ℤ) - (load U p v.val x : ℤ) := by
  classical
  rw [load_succ U p v.isLt x]
  by_cases h : p v = x <;> simp [hv, h]
  omega

end KroneckerAlgebraic.PrecursorDetails
