import KroneckerAlgebraic.CountingBijection
import KroneckerAlgebraic.CycleSystem
import Mathlib.Data.Fintype.Vector
/-! Colored walks, root debt and matrix coefficients (Definitions 2.36 and 4.1, Lemma 4.3). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack

/-- Definitions 2.31–2.32. Colors on the continuity alphabet `KroneckerStack.ColoredEdge m`. -/
def coloredAlphabetEquiv (m : ℕ) :
    (Σ _h : Bool, Σ k : Fin (m + 1), Fin (m.choose k.val)) ≃ ColoredEdge m where
  toFun p := ⟨if p.1 then .H p.2.1.val else .V p.2.1.val,
    by cases p with | mk h p => cases h <;> exact Nat.le_of_lt_succ p.1.isLt,
    by cases p with | mk h p => cases h <;> exact p.2⟩
  invFun e := match e with
    | ⟨.H k, hk, c⟩ => ⟨true, ⟨k, by exact Nat.lt_succ_of_le hk⟩, c⟩
    | ⟨.V k, hk, c⟩ => ⟨false, ⟨k, by exact Nat.lt_succ_of_le hk⟩, c⟩
  left_inv := by rintro ⟨h, k, c⟩; cases h <;> rfl
  right_inv := by rintro ⟨e, he, c⟩; cases e <;> rfl

instance (m : ℕ) : Fintype (ColoredEdge m) :=
  Fintype.ofEquiv _ (coloredAlphabetEquiv m)

instance (m : ℕ) (h : Bool) (k : ℕ) : Fintype (Letter m h k) :=
  Fintype.ofFinite _

def letterEquiv (m k : ℕ) (h : Bool) (hk : k ≤ m) : Fin (m.choose k) ≃ Letter m h k where
  toFun c := ⟨⟨if h then .H k else .V k, by cases h <;> exact hk,
    by cases h <;> exact c⟩, rfl⟩
  invFun e := by
    rcases e with ⟨⟨e, he, c⟩, hp⟩
    dsimp at hp
    subst e
    cases h <;> exact c
  left_inv := by intro c; cases h <;> rfl
  right_inv := by
    rintro ⟨⟨e, he, c⟩, hp⟩
    dsimp at hp
    subst e
    cases h <;> rfl

theorem card_letter (m k : ℕ) (h : Bool) (hk : k ≤ m) :
    Nat.card (Letter m h k) = m.choose k := by
  rw [← Nat.card_congr (letterEquiv m k h hk)]
  simp

/-- Definitions 2.19 and 2.20(1)–(2), pp. 12–13. In (2.25) the cycle arrow
with tail `i` has head `cycleNext i`. The successor of the last vertex is zero. -/
def cycleNext {L : ℕ} (a : Fin L) : Fin L :=
  ⟨(a.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Definition 2.20(3), (2.26). At vertex `a`, the next letter must match
`W a`, the direction of edge number `a.val + 1`, to advance to `cycleNext a`. -/
def follow {m L : ℕ} (W : Fin L → Bool) : List (ColoredEdge m) → Fin L → Option (Fin L)
  | [], a => some a
  | e :: w, a => if W a = e.edge.isHorizontal then follow W w (cycleNext a) else none

/-- Definition 2.28, specialized to an orientation word on the labelled cycle. -/
def Walk {m L : ℕ} (W : Fin L → Bool) (a b : Fin L) (w : List (ColoredEdge m)) : Prop :=
  follow W w a = some b

@[simp] theorem walk_nil {m L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    Walk (m := m) W a b [] ↔ a = b := by simp [Walk, follow]

theorem follow_append {m L : ℕ} (W : Fin L → Bool) (w v : List (ColoredEdge m))
    (a : Fin L) : follow W (w ++ v) a = (follow W w a).bind (follow W v) := by
  induction w generalizing a with
  | nil => rfl
  | cons e w ih => simp only [List.cons_append, follow]; split <;> simp_all

/-- Lemma 2.41 in the word model. The two parts of a walk share a cycle vertex. -/
theorem walk_append {m L : ℕ} (W : Fin L → Bool) (a b : Fin L)
    (w v : List (ColoredEdge m)) :
    Walk W a b (w ++ v) ↔ ∃ c, Walk W a c w ∧ Walk W c b v := by
  simp only [Walk, follow_append, Option.bind_eq_some_iff]

theorem walk_endpoint_unique {m L : ℕ} {W : Fin L → Bool} {a b c : Fin L}
    {w : List (ColoredEdge m)} (h : Walk W a b w) (h' : Walk W a c w) : b = c :=
  Option.some.inj (h.symm.trans h')

/-- Lemma 2.42. Orientation and endpoint of a one-letter walk. -/
theorem walk_letter {m L k : ℕ} {h : Bool} (W : Fin L → Bool) (a b : Fin L)
    (e : Letter m h k) : Walk W a b [e.val] ↔
      W a = h ∧ b.val = (a.val + 1) % L := by
  have he : e.val.edge.isHorizontal = h := by rw [e.property]; cases h <;> rfl
  simp only [Walk, follow, he]
  by_cases hh : W a = h
  · simp only [hh, ↓reduceIte, Option.some.injEq, true_and]
    exact ⟨fun h => congrArg Fin.val h.symm, fun h => Fin.ext h.symm⟩
  · simp [hh]

/-- Lemma 2.37. Fixed-length subsets of colored words are finite. -/
instance finite_words (m n : ℕ) (P : List (ColoredEdge m) → Prop) :
    Finite {w : List (ColoredEdge m) // w.length = n ∧ P w} :=
  Finite.of_injective (β := List.Vector (ColoredEdge m) n)
    (fun w => ⟨w.val, w.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg List.Vector.toList h))

/-- Definition 2.36. At zero debt the word is connected, and at positive debt it is partial. -/
def IsRDebtColGrPath (m j d : ℕ) (w : List (ColoredEdge m)) : Prop :=
  if j = 0 then Connected m (w.map ColoredEdge.edge) d
  else Partial m (w.map ColoredEdge.edge) j d

/-- Definition 2.36 with prescribed endpoints, length, debt and balance. -/
abbrev RDebtColGrPathWords {L : ℕ} (m j d : ℕ) (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :=
  {w : List (ColoredEdge m) // w.length = n ∧ Walk W a b w ∧ IsRDebtColGrPath m j d w}

instance {L : ℕ} (m j d : ℕ) (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Fintype (RDebtColGrPathWords m j d W a b n) := Fintype.ofFinite _

/-- Definition 4.1. Number of colored words contributing to the coefficient of t^n u^d. -/
def rDebtCount {L : ℕ} (m j : ℕ) (W : Fin L → Bool) (a b : Fin L) (n d : ℕ) : ℕ :=
  Nat.card (RDebtColGrPathWords m j d W a b n)

/-- Lemma 2.37, Claim 2(b), for natural relative balances. -/
theorem isRDebtColGrPath_balance_lt_length {m j d : ℕ} {w : List (ColoredEdge m)}
    (h : IsRDebtColGrPath m j d w) : d < w.length := by
  unfold IsRDebtColGrPath at h
  split_ifs at h
  · simpa using connected_balance_lt_length h
  · simpa using partial_balance_lt_length h

/-- Lemma 2.37, Claim 2(b). Counts vanish at balances at least the word length. -/
theorem rDebtCount_zero_of_le {m j n d L : ℕ} {W : Fin L → Bool} {a b : Fin L}
    (hnd : n ≤ d) : rDebtCount m j W a b n d = 0 := by
  have hi : IsEmpty (RDebtColGrPathWords m j d W a b n) := ⟨by
    intro w
    have h := isRDebtColGrPath_balance_lt_length w.property.2.2
    rw [w.property.1] at h
    omega⟩
  simp [rDebtCount, Nat.card_eq_fintype_card]

/-- Definition 4.1. A root-debt matrix entry with colored counts as coefficients. -/
def rDebtSeries {L : ℕ} (m j : ℕ) (W : Fin L → Bool) (a b : Fin L) : BalanceSeries :=
  PowerSeries.mk fun n => ∑ d ∈ Finset.range n,
    Polynomial.C (rDebtCount m j W a b n d : ℚ) * Polynomial.X ^ d

@[simp] theorem rDebtSeries_coeff {m j n d L : ℕ} {W : Fin L → Bool} {a b : Fin L} :
    (PowerSeries.coeff n (rDebtSeries m j W a b)).coeff d =
      (rDebtCount m j W a b n d : ℚ) := by
  simp only [rDebtSeries, PowerSeries.coeff_mk]
  by_cases hd : d < n
  · simp [hd]
  · rw [rDebtCount_zero_of_le (Nat.le_of_not_gt hd)]
    simp [hd]

/-- Definitions 4.1 and 4.8. Matrix entries indexed by debt and endpoints. -/
def countingSystem {m L : ℕ} (W : Fin L → Bool) : RDebtCountIdx m L → BalanceSeries :=
  fun i => rDebtSeries m i.1.val W i.2.1 i.2.2

end KroneckerAlgebraic
