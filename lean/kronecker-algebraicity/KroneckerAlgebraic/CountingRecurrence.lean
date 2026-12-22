import KroneckerAlgebraic.WordCounting
/-! Cardinality recurrences with binomial color multiplicities for Lemma 4.7. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack

abbrev ChildSplit (d : ℕ) := {p : ℕ × ℕ // p.1 + p.2 + 1 = d}
instance (d : ℕ) : Fintype (ChildSplit d) := by
  haveI : Finite (ChildSplit d) :=
    Finite.of_injective (β := Fin (d + 1) × Fin (d + 1))
      (fun p => (⟨p.val.1, by have := p.property; omega⟩,
        ⟨p.val.2, by have := p.property; omega⟩))
      (fun _ _ h => Subtype.ext (Prod.ext (congrArg (fun x => x.1.val) h)
        (congrArg (fun x => x.2.val) h)))
  exact Fintype.ofFinite _

def rootWord {m j d : ℕ} (p : RootData m j d) : List (ColoredEdge m) := [p.val.val]
def horizontalWord {m j d : ℕ} (p : HorizontalData m j d) : List (ColoredEdge m) :=
  p.val.1.val ++ [p.val.2.val]
def childWord {m j d : ℕ} (p : ChildData m j d) : List (ColoredEdge m) :=
  p.2.1.val ++ p.2.2.val
def verticalWord {m j d : ℕ} (p : VerticalData m j d) : List (ColoredEdge m) :=
  p.2.1.val ++ [p.2.2.val]

theorem rootWord_injective {m j d : ℕ} : Function.Injective (rootWord (m := m) (j := j) (d := d)) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  simpa [rootWord] using h

theorem horizontalWord_injective {m j d : ℕ} : Function.Injective (horizontalWord (m := m) (j := j) (d := d)) := by
  intro x y h
  have hh := partialDataWord_injective (a₁ := .inr (.inl x)) (a₂ := .inr (.inl y)) h
  simpa using hh

theorem childWord_injective {m j d : ℕ} : Function.Injective (childWord (m := m) (j := j) (d := d)) := by
  intro x y h
  have hh := partialDataWord_injective (a₁ := .inr (.inr (.inl x))) (a₂ := .inr (.inr (.inl y))) h
  simpa using hh

theorem verticalWord_injective {m j d : ℕ} : Function.Injective (verticalWord (m := m) (j := j) (d := d)) := by
  intro x y h
  have hh := partialDataWord_injective (a₁ := .inr (.inr (.inr x))) (a₂ := .inr (.inr (.inr y))) h
  simpa using hh

instance {m j d L : ℕ} (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Finite (WordSlice (rootWord (m := m) (j := j) (d := d)) W a b n) :=
  finite_wordSlice _ rootWord_injective W a b n
instance {m j d L : ℕ} (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Finite (WordSlice (horizontalWord (m := m) (j := j) (d := d)) W a b n) :=
  finite_wordSlice _ horizontalWord_injective W a b n
instance {m j d L : ℕ} (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Finite (WordSlice (childWord (m := m) (j := j) (d := d)) W a b n) :=
  finite_wordSlice _ childWord_injective W a b n
instance {m j d L : ℕ} (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Finite (WordSlice (verticalWord (m := m) (j := j) (d := d)) W a b n) :=
  finite_wordSlice _ verticalWord_injective W a b n

instance {m L : ℕ} {A B : Type} (f : A → List (ColoredEdge m)) (g : B → List (ColoredEdge m))
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ)
    [Finite (WordSlice f W a b n)] [Finite (WordSlice g W a b n)] :
    Finite (WordSlice (Sum.elim f g) W a b n) :=
  Finite.of_equiv _ (sliceSumEquiv f g W a b n).symm

def partialFiberEquiv {m j d L : ℕ} (hj : 0 < j)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    RDebtColGrPathWords m j d W a b n ≃ WordSlice (partialDataWord (m := m) (j := j) (d := d)) W a b n :=
  (Equiv.subtypeEquivRight (fun _ => by simp only [IsRDebtColGrPath, Nat.ne_of_gt hj, ↓reduceIte])).trans
    ((wordFiberEquiv (fun w => Partial m (w.map ColoredEdge.edge) j d) W a b n).trans
      (partialEquivOn m j d hj (fun w => w.length = n ∧ Walk W a b w)).symm)

def completedFiberEquiv {m d L : ℕ} (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    RDebtColGrPathWords m 0 d W a b n ≃ WordSlice (verticalWord (m := m) (j := 0) (d := d)) W a b n :=
  (wordFiberEquiv (fun w => Connected m (w.map ColoredEdge.edge) d) W a b n).trans
    (completedEquivOn m d (fun w => w.length = n ∧ Walk W a b w)).symm

theorem rDebtCount_partial_split {m j d L : ℕ} (hj : 0 < j)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    rDebtCount m j W a b n d =
      Nat.card (WordSlice (rootWord (m := m) (j := j) (d := d)) W a b n) +
      (Nat.card (WordSlice (horizontalWord (m := m) (j := j) (d := d)) W a b n) +
      (Nat.card (WordSlice (childWord (m := m) (j := j) (d := d)) W a b n) +
      Nat.card (WordSlice (verticalWord (m := m) (j := j) (d := d)) W a b n))) := by
  rw [rDebtCount, Nat.card_congr (partialFiberEquiv hj W a b n)]
  have hf : partialDataWord (m := m) (j := j) (d := d) =
      Sum.elim rootWord (Sum.elim horizontalWord (Sum.elim childWord verticalWord)) := by
    funext p
    rcases p with p | p | p | p <;> rfl
  rw [hf, card_sliceSum, card_sliceSum, card_sliceSum]

theorem card_rootSlice {m j d L : ℕ} (hj : j ≤ m)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Nat.card (WordSlice (rootWord (m := m) (j := j) (d := d)) W a b (n + 1)) =
      if n = 0 ∧ d = 0 then m.choose j * cycleIndicator W true a b else 0 := by
  by_cases hnd : n = 0 ∧ d = 0
  · let e : WordSlice (rootWord (m := m) (j := j) (d := d)) W a b (n + 1) ≃
        TransitionLetter m j true W a b :=
      { toFun := fun x => ⟨x.val.val, x.property.2⟩
        invFun := fun x => ⟨⟨x.val, hnd.2⟩, by simp [rootWord, hnd.1], x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_transitionLetter m j true hj]
    simp [hnd]
  · have : IsEmpty (WordSlice (rootWord (m := m) (j := j) (d := d)) W a b (n + 1)) := ⟨by
      intro x
      apply hnd
      refine ⟨?_, x.val.property⟩
      have hl := x.property.1
      simp only [rootWord, List.length_singleton] at hl
      omega⟩
    simp [hnd]

theorem card_horizontalSlice {m j d L : ℕ} (hj : 0 < j)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Nat.card (WordSlice (horizontalWord (m := m) (j := j) (d := d)) W a b (n + 1)) =
      if 0 < d then ∑ c : Fin L, rDebtCount m j W a c n (d - 1) * cycleIndicator W true c b else 0 := by
  by_cases hd : 0 < d
  · let e : WordSlice (horizontalWord (m := m) (j := j) (d := d)) W a b (n + 1) ≃
        WordSlice (fun p : PartialWord m j (d - 1) × Letter m true 0 => p.1.val ++ [p.2.val]) W a b (n + 1) :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hd⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_appendLetter _ true 0 (by omega)]
    simp only [hd, ↓reduceIte, Nat.choose_zero_right, one_mul,
      rDebtCount, RDebtColGrPathWords, WordFiber, IsRDebtColGrPath, Nat.ne_of_gt hj]
  · have : IsEmpty (WordSlice (horizontalWord (m := m) (j := j) (d := d)) W a b (n + 1)) :=
      ⟨fun x => hd x.val.property⟩
    simp [hd]

theorem card_verticalSlice {m j d L : ℕ}
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Nat.card (WordSlice (verticalWord (m := m) (j := j) (d := d)) W a b (n + 1)) =
      ∑ k : Fin (m + 1), ∑ c : Fin L,
        rDebtCount m (j + 1) W a c n (d + k.val) *
          (m.choose k.val * cycleIndicator W false c b) := by
  unfold verticalWord
  rw [Nat.card_congr (sliceSigmaEquiv
    (fun (k : Fin (m + 1)) (p : PartialWord m (j + 1) (d + k.val) × Letter m false k.val) =>
      p.1.val ++ [p.2.val]) W a b (n + 1))]
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [card_appendLetter _ false k.val (Nat.le_of_lt_succ k.isLt)]
  rfl

theorem card_childSlice {m j d L : ℕ} (hj : 0 < j)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Nat.card (WordSlice (childWord (m := m) (j := j) (d := d)) W a b n) =
      ∑ bc : ChildSplit d, ∑ l : LengthSplit n, ∑ c : Fin L,
        rDebtCount m j W a c l.val.1 bc.val.1 * rDebtCount m 0 W c b l.val.2 bc.val.2 := by
  unfold childWord
  rw [Nat.card_congr (sliceSigmaEquiv
    (fun (bc : ChildSplit d) (p : PartialWord m j bc.val.1 × ConnectedWord m bc.val.2) =>
      p.1.val ++ p.2.val) W a b n)]
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro bc _
  rw [card_appendSlice]
  simp only [rDebtCount, RDebtColGrPathWords, WordFiber, IsRDebtColGrPath, Nat.ne_of_gt hj, ↓reduceIte]

/-- Lemma 4.7, Claim 2, at the level of individual coefficients. -/
theorem rDebtCount_completed {m d L : ℕ} (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    rDebtCount m 0 W a b (n + 1) d =
      ∑ k : Fin (m + 1), ∑ c : Fin L,
        rDebtCount m 1 W a c n (d + k.val) *
          (m.choose k.val * cycleIndicator W false c b) := by
  rw [rDebtCount, Nat.card_congr (completedFiberEquiv W a b (n + 1))]
  exact card_verticalSlice W a b n

/-- Lemma 4.7, Claim 1, at the level of individual coefficients. -/
theorem rDebtCount_partial {m j d L : ℕ} (hj : 0 < j) (hjm : j ≤ m)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    rDebtCount m j W a b (n + 1) d =
      (if n = 0 ∧ d = 0 then m.choose j * cycleIndicator W true a b else 0) +
      (if 0 < d then ∑ c : Fin L, rDebtCount m j W a c n (d - 1) * cycleIndicator W true c b else 0) +
      (∑ bc : ChildSplit d, ∑ l : LengthSplit (n + 1), ∑ c : Fin L,
        rDebtCount m j W a c l.val.1 bc.val.1 * rDebtCount m 0 W c b l.val.2 bc.val.2) +
      ∑ k : Fin (m + 1), ∑ c : Fin L,
        rDebtCount m (j + 1) W a c n (d + k.val) *
          (m.choose k.val * cycleIndicator W false c b) := by
  rw [rDebtCount_partial_split hj W a b (n + 1), card_rootSlice hjm,
    card_horizontalSlice hj, card_childSlice hj, card_verticalSlice]
  omega

end KroneckerAlgebraic
