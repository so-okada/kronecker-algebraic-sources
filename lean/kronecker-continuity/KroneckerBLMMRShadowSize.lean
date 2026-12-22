import KroneckerBLMMRFreeExtension
import KroneckerPublishedEnumerationApplication

/-!
# Counting free vertical edges

Read two periods of the debt walk. During the second period a free vertical
edge lowers the running minimum by one. All other steps leave it unchanged.
The proof works for arbitrary grades of total horizontal weight at most the
number of vertical edges. It requires neither compatibility nor coprimality.
-/

set_option autoImplicit false
namespace BLMMRPrimitive

open KroneckerStack KroneckerCompatibility KroneckerWeights KroneckerDyck
open KroneckerSourceCompatibility KroneckerSourceHorizontalShadow
open KroneckerSourceGradingDictionary KroneckerSourceIntervalCounts
open KroneckerSourcePeriodicSums KroneckerSourcePartitions
open scoped BigOperators Classical

noncomputable def freeSet {m N : ℕ} (shape : ℕ → Bool) (d : Grades m N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => shape i.val = false ∧ ¬ covered (rawTrace shape d) N i.val)

private def low (E : ℕ → Edge) : ℕ → ℤ
  | 0 => 0
  | n+1 => min (low E n) (debt E (n+1))

variable {E : ℕ → Edge} {N : ℕ}

private theorem low_le (E : ℕ → Edge) {i n : ℕ} (hi : i ≤ n) : low E n ≤ debt E i := by
  induction n with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact le_rfl
  | succ n ih =>
    rw [low]
    by_cases h : i ≤ n
    · exact (min_le_left _ _).trans (ih h)
    · have he : i = n + 1 := by omega
      rw [he]
      exact min_le_right _ _

/-- The last minimum has no later return before or at n. -/
private theorem last_low (E : ℕ → Edge) (n : ℕ) :
    ∃ u, u ≤ n ∧ debt E u = low E n ∧ Active E u n := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, rfl, ?_⟩
    intro k hk hk'
    omega
  | succ n ih =>
    rw [low]
    by_cases h : debt E (n+1) ≤ low E n
    · rw [min_eq_right h]
      refine ⟨n+1, le_rfl, rfl, ?_⟩
      intro k hk hk'
      omega
    · rw [min_eq_left (by omega : low E n ≤ debt E (n+1))]
      obtain ⟨u, hu, he, ha⟩ := ih
      refine ⟨u, by omega, he, ?_⟩
      intro k hk hk'
      by_cases hkn : k ≤ n
      · exact ha k hk hkn
      · have heq : k = n + 1 := by omega
        rw [heq]
        omega

private theorem period_debt (hp : ∀ i, E (i+N) = E i) (i : ℕ) :
    debt E (i+N) = debt E i + debt E N :=
  walk_add_period hp Edge.debtChange i

private theorem period_low (hp : ∀ i, E (i+N) = E i) (hn : debt E N ≤ 0) :
    low E (N+N) = low E N + debt E N := by
  apply le_antisymm
  · obtain ⟨u, hu, he, _⟩ := last_low E N
    have hl := low_le E (show u+N ≤ N+N by omega)
    rw [period_debt hp, he] at hl
    exact hl
  · obtain ⟨u, hu, he, _⟩ := last_low E (N+N)
    by_cases h : u ≤ N
    · have hl := low_le E h
      omega
    · have hl := low_le E (show u-N ≤ N by omega)
      have hd := period_debt hp (u-N)
      rw [Nat.sub_add_cancel (by omega : N ≤ u)] at hd
      omega

/-- The cyclic shadow test for a vertical at v is strict separation from
the running minimum at the corresponding vertex v+N. -/
private theorem covered_iff_high (hp : ∀ i, E (i+N) = E i) (hn : debt E N ≤ 0)
    {v : ℕ} (hv : v < N) (he : Vertical E v) :
    covered E N v ↔ low E (v+N) < debt E (v+N) := by
  constructor
  · rintro ⟨u, hu, huP, hs⟩
    have ha := (shadow_iff_active huP).mp hs
    by_cases huv : u ≤ v
    · have hne : u ≠ v := by
        rintro rfl
        obtain ⟨_, _, hh⟩ := huP
        obtain ⟨_, hv'⟩ := he
        rw [hh] at hv'
        contradiction
      rw [lift, ite_eq_left huv] at ha
      have hi := ha v (lt_of_le_of_ne huv hne) le_rfl
      apply lt_of_le_of_lt (low_le E (show u+N ≤ v+N by omega))
      rw [period_debt hp u, period_debt hp v]
      omega
    · rw [lift, ite_eq_right huv] at ha
      exact lt_of_le_of_lt (low_le E (show u ≤ v+N by omega)) (ha (v+N) (by omega) le_rfl)
  · intro hhigh
    obtain ⟨u, hu, heq, ha⟩ := last_low E (v+N)
    have hlt : u < v+N := by
      by_contra h
      have hEq : u = v+N := by omega
      rw [hEq] at heq
      omega
    have hpos : PositiveH E u := by
      have hi := ha (u+1) (by omega) (by omega)
      rw [debt_step] at hi
      cases h : E u with
      | H g =>
        rw [h] at hi
        simp only [Edge.debtChange] at hi
        exact ⟨g, by omega, h⟩
      | V g =>
        rw [h] at hi
        simp only [Edge.debtChange] at hi
        omega
    -- An active interval cannot contain a whole period of nonpositive debt.
    have hvu : v < u := by
      by_contra h
      have hi := ha (u+N) (by omega) (by omega)
      rw [period_debt hp] at hi
      omega
    by_cases huN : u < N
    · refine ⟨u, huN, hpos, (shadow_iff_active hpos).mpr ?_⟩
      simpa only [lift, ite_eq_right (not_le.mpr hvu)] using ha
    · have hback : u-N+N = u := by omega
      have hp' : PositiveH E (u-N) := by
        have he' := hp (u-N)
        rw [hback] at he'
        simpa only [PositiveH, he'] using hpos
      refine ⟨u-N, by omega, hp', (shadow_iff_active hp').mpr ?_⟩
      rw [lift, ite_eq_left (by omega : u-N ≤ v)]
      intro k hk hkv
      have hi := ha (k+N) (by omega) (by omega)
      have hd := period_debt hp (u-N)
      rw [hback] at hd
      rw [period_debt hp k] at hi
      omega

private theorem free_step (hp : ∀ i, E (i+N) = E i) (hn : debt E N ≤ 0)
    {v : ℕ} (hv : v < N) :
    (if Vertical E v ∧ ¬ covered E N v then (1 : ℤ) else 0) =
      low E (v+N) - low E (v+1+N) := by
  have hl := low_le E (le_refl (v+N))
  have hstep : low E (v+N+1) = min (low E (v+N)) (debt E (v+N+1)) := rfl
  rw [show v+1+N = v+N+1 by omega, hstep, debt_step, hp v]
  cases he : E v with
  | H g =>
    have hx : ¬ Vertical E v := by simp [Vertical, he]
    have hout : ¬ (Vertical E v ∧ ¬ covered E N v) := fun h => hx h.1
    rw [ite_eq_right hout]
    simp only [Edge.debtChange]
    rw [min_eq_left (by omega : low E (v+N) ≤ debt E (v+N) + (g : ℤ)), sub_self]
  | V g =>
    have hx : Vertical E v := ⟨g, he⟩
    have hs := covered_iff_high hp hn hv hx
    simp only [Edge.debtChange]
    by_cases hc : covered E N v
    · have hi := hs.mp hc
      have hout : ¬ (Vertical E v ∧ ¬ covered E N v) := fun h => h.2 hc
      rw [ite_eq_right hout, min_eq_left (by omega : low E (v+N) ≤ debt E (v+N) + (-1)), sub_self]
    · have hi := mt hs.mpr hc
      have hin : Vertical E v ∧ ¬ covered E N v := ⟨hx, hc⟩
      rw [ite_eq_left hin, min_eq_right (by omega : debt E (v+N) + (-1) ≤ low E (v+N))]
      omega

private theorem drops (E : ℕ → Edge) (N n : ℕ) :
    (∑ i ∈ Finset.range n, (low E (i+N) - low E (i+1+N))) =
      low E N - low E (n+N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem freeSet_debt {m : ℕ} (shape : ℕ → Bool) (d : Grades m N)
    (hn : debt (rawTrace shape d) N ≤ 0) :
    ((freeSet shape d).card : ℤ) = -debt (rawTrace shape d) N := by
  let F := rawTrace shape d
  have hp (i : ℕ) : F (i+N) = F i := by
    dsimp only [F]
    rw [raw_eq_representative]
    exact trace_periodic _ _ _
  calc
    ((freeSet shape d).card : ℤ) =
        ∑ i : Fin N, if shape i.val = false ∧ ¬ covered F N i.val then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      simp [freeSet, F]
    _ = ∑ i : Fin N, (low F (i.val+N) - low F (i.val+1+N)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hv : Vertical F i.val ↔ shape i.val = false := by
        unfold Vertical F
        rw [raw_before shape d i.val i.isLt]
        cases shape i.val <;> simp
      simpa only [hv] using free_step hp hn i.isLt
    _ = low F N - low F (N+N) := by
      have ht := drops F N N
      rw [← Fin.sum_univ_eq_sum_range] at ht
      exact ht
    _ = -debt F N := by rw [period_low hp hn]; ring

theorem freeSet_card {m r s q : ℕ} (hr : 0 < r) (hs : 0 < s) (hq : q ≤ s)
    (d : Grades m (r+s)) (h : hTotal (pathShape r s) (fun i => (d i).val) = q) :
    (freeSet (pathShape r s) d).card = s - q := by
  let F := rawTrace (pathShape r s) d
  have hh : hWeight F 0 (r+s) = (q : ℤ) := by
    rw [← h]
    exact (horizontal_total_cast (pathShape r s) (fun i => (d i).val)).symm
  have hv : KroneckerSourceIntervalCounts.vCount F 0 (r+s) = (s : ℤ) := by
    dsimp only [F]
    rw [raw_eq_representative, vCount_edges, (path_dimensions hr hs).2]
  have hd := KroneckerSourceIntervalCounts.debt_interval F 0 (r+s) (Nat.zero_le _)
  rw [hh, hv, show debt F 0 = 0 from rfl, sub_zero] at hd
  have hn : debt F (r+s) ≤ 0 := by omega
  have hc := freeSet_debt (pathShape r s) d hn
  change ((freeSet (pathShape r s) d).card : ℤ) = -debt F (r+s) at hc
  omega

end BLMMRPrimitive
