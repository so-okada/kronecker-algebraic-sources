import KroneckerAlgebraic.CycleCounting
/-! Colored word concatenation and single-edge counts in the recurrences of Lemma 4.7. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack

abbrev WordFiber {m L : ℕ} (P : List (ColoredEdge m) → Prop)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :=
  {w : List (ColoredEdge m) // w.length = n ∧ Walk W a b w ∧ P w}

instance {m L : ℕ} (P : List (ColoredEdge m) → Prop)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) : Fintype (WordFiber P W a b n) :=
  Fintype.ofFinite _

abbrev WordSlice {m L : ℕ} {α : Type} (f : α → List (ColoredEdge m))
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :=
  {x : α // (f x).length = n ∧ Walk W a b (f x)}

theorem finite_wordSlice {m L : ℕ} {α : Type} (f : α → List (ColoredEdge m))
    (hf : Function.Injective f) (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Finite (WordSlice f W a b n) :=
  Finite.of_injective (β := List.Vector (ColoredEdge m) n)
    (fun x => ⟨f x.val, x.property.1⟩)
    (fun _ _ h => Subtype.ext (hf (congrArg List.Vector.toList h)))

/-- A finite-length fiber of a predicate is the corresponding slice of its subtype. -/
def wordFiberEquiv {m L : ℕ} (P : List (ColoredEdge m) → Prop)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    WordFiber P W a b n ≃ WordSlice (fun x : {w // P w} => x.val) W a b n where
  toFun w := ⟨⟨w.val, w.property.2.2⟩, w.property.1, w.property.2.1⟩
  invFun w := ⟨w.val.val, w.property.1, w.property.2, w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev LengthSplit (n : ℕ) := {p : ℕ × ℕ // p.1 + p.2 = n}

instance (n : ℕ) : Fintype (LengthSplit n) :=
  Fintype.ofFinset (p := {p : ℕ × ℕ | p.1 + p.2 = n})
    (Finset.antidiagonal n) (by intro p; simp)

abbrev AppendFiber {m L : ℕ} (P Q : List (ColoredEdge m) → Prop)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :=
  Σ l : LengthSplit n, Σ c : Fin L,
    WordFiber P W a c l.val.1 × WordFiber Q W c b l.val.2

def appendFiberWord {m L : ℕ} {P Q : List (ColoredEdge m) → Prop}
    {W : Fin L → Bool} {a b : Fin L} {n : ℕ} (x : AppendFiber P Q W a b n) :
    {w // P w} × {w // Q w} :=
  (⟨x.2.2.1.val, x.2.2.1.property.2.2⟩, ⟨x.2.2.2.val, x.2.2.2.property.2.2⟩)

def appendFiberAssemble {m L : ℕ} {P Q : List (ColoredEdge m) → Prop}
    {W : Fin L → Bool} {a b : Fin L} {n : ℕ} (x : AppendFiber P Q W a b n) :
    WordSlice (fun p : {w // P w} × {w // Q w} => p.1.val ++ p.2.val) W a b n :=
  ⟨appendFiberWord x, by simpa [appendFiberWord, x.2.2.1.property.1,
    x.2.2.2.property.1] using x.1.property,
    (walk_append W a b _ _).mpr ⟨x.2.1, x.2.2.1.property.2.1, x.2.2.2.property.2.1⟩⟩

theorem appendFiberAssemble_bijective {m L : ℕ} {P Q : List (ColoredEdge m) → Prop}
    {W : Fin L → Bool} {a b : Fin L} {n : ℕ} :
    Function.Bijective (appendFiberAssemble (P := P) (Q := Q) (W := W) (a := a) (b := b) (n := n)) := by
  constructor
  · intro x y he
    have hw : x.2.2.1.val = y.2.2.1.val := congrArg (fun z => z.val.1.val) he
    have hv : x.2.2.2.val = y.2.2.2.val := congrArg (fun z => z.val.2.val) he
    have hl : x.1 = y.1 := by
      apply Subtype.ext
      apply Prod.ext
      · exact x.2.2.1.property.1.symm.trans ((congrArg List.length hw).trans y.2.2.1.property.1)
      · exact x.2.2.2.property.1.symm.trans ((congrArg List.length hv).trans y.2.2.2.property.1)
    have hc : x.2.1 = y.2.1 :=
      walk_endpoint_unique x.2.2.1.property.2.1 (hw ▸ y.2.2.1.property.2.1)
    cases x with
    | mk l x =>
      cases y with
      | mk l' y =>
        dsimp at hl
        subst l'
        cases x with
        | mk c x =>
          cases y with
          | mk c' y =>
            dsimp at hc
            subst c'
            have hxy : x = y := Prod.ext (Subtype.ext hw) (Subtype.ext hv)
            subst y
            rfl
  · rintro ⟨⟨⟨w, hw⟩, ⟨v, hv⟩⟩, hn, ht⟩
    obtain ⟨c, hc, hc'⟩ := (walk_append W a b w v).mp ht
    exact ⟨⟨⟨(w.length, v.length), by simpa using hn⟩, c,
      ⟨w, rfl, hc, hw⟩, ⟨v, rfl, hc', hv⟩⟩, rfl⟩

def appendFiberEquiv {m L : ℕ} (P Q : List (ColoredEdge m) → Prop)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    AppendFiber P Q W a b n ≃
      WordSlice (fun p : {w // P w} × {w // Q w} => p.1.val ++ p.2.val) W a b n :=
  Equiv.ofBijective appendFiberAssemble appendFiberAssemble_bijective

theorem card_appendSlice {m L : ℕ} (P Q : List (ColoredEdge m) → Prop)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Nat.card (WordSlice (fun p : {w // P w} × {w // Q w} => p.1.val ++ p.2.val) W a b n) =
      ∑ l : LengthSplit n, ∑ c : Fin L,
        Nat.card (WordFiber P W a c l.val.1) * Nat.card (WordFiber Q W c b l.val.2) := by
  rw [← Nat.card_congr (appendFiberEquiv P Q W a b n)]
  simp only [AppendFiber, Nat.card_sigma, Nat.card_prod]

def sliceSigmaEquiv {m L : ℕ} {ι : Type} {A : ι → Type}
    (f : ∀ i, A i → List (ColoredEdge m)) (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    WordSlice (fun p : Σ i, A i => f p.1 p.2) W a b n ≃
      Σ i, WordSlice (f i) W a b n where
  toFun x := ⟨x.val.1, x.val.2, x.property⟩
  invFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sliceSumEquiv {m L : ℕ} {A B : Type}
    (f : A → List (ColoredEdge m)) (g : B → List (ColoredEdge m))
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    WordSlice (Sum.elim f g) W a b n ≃ WordSlice f W a b n ⊕ WordSlice g W a b n :=
  Equiv.subtypeSum

theorem card_sliceSum {m L : ℕ} {A B : Type}
    (f : A → List (ColoredEdge m)) (g : B → List (ColoredEdge m))
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ)
    [Finite (WordSlice f W a b n)] [Finite (WordSlice g W a b n)] :
    Nat.card (WordSlice (Sum.elim f g) W a b n) =
      Nat.card (WordSlice f W a b n) + Nat.card (WordSlice g W a b n) := by
  rw [Nat.card_congr (sliceSumEquiv f g W a b n), Nat.card_sum]

def cycleIndicator {L : ℕ} (W : Fin L → Bool) (h : Bool) (a b : Fin L) : ℕ :=
  if W a = h ∧ b.val = (a.val + 1) % L then 1 else 0

@[simp] theorem cast_cycleIndicator {L : ℕ} (W : Fin L → Bool) (h : Bool) (a b : Fin L) :
    (cycleIndicator W h a b : ℚ) = cycleMatrix W h a b := by
  simp only [cycleIndicator, cycleMatrix]
  split <;> simp

abbrev TransitionLetter {L : ℕ} (m k : ℕ) (h : Bool)
    (W : Fin L → Bool) (a b : Fin L) :=
  {e : Letter m h k // Walk W a b [e.val]}

instance {L : ℕ} (m k : ℕ) (h : Bool) (W : Fin L → Bool) (a b : Fin L) :
    Fintype (TransitionLetter m k h W a b) := Fintype.ofFinite _

theorem card_transitionLetter {L : ℕ} (m k : ℕ) (h : Bool) (hk : k ≤ m)
    (W : Fin L → Bool) (a b : Fin L) :
    Nat.card (TransitionLetter m k h W a b) = m.choose k * cycleIndicator W h a b := by
  have he : TransitionLetter m k h W a b ≃
      {_e : Letter m h k // W a = h ∧ b.val = (a.val + 1) % L} :=
    Equiv.subtypeEquivRight (fun e => walk_letter W a b e)
  rw [Nat.card_congr he]
  by_cases hh : W a = h ∧ b.val = (a.val + 1) % L
  · simpa [hh, cycleIndicator, Nat.card_eq_fintype_card] using card_letter m k h hk
  · simp [hh, cycleIndicator]

/-- Appending a single labeled edge fixes the prefix length and the intermediate state. -/
def appendLetterAssemble {m L : ℕ} {P : List (ColoredEdge m) → Prop} {h : Bool} {k : ℕ}
    {W : Fin L → Bool} {a b : Fin L} {n : ℕ}
    (x : Σ c : Fin L, WordFiber P W a c n × TransitionLetter m k h W c b) :
    WordSlice (fun p : {w // P w} × Letter m h k => p.1.val ++ [p.2.val]) W a b (n + 1) :=
  ⟨(⟨x.2.1.val, x.2.1.property.2.2⟩, x.2.2.val),
    by simp [x.2.1.property.1],
    (walk_append W a b _ _).mpr ⟨x.1, x.2.1.property.2.1, x.2.2.property⟩⟩

theorem appendLetterAssemble_bijective {m L : ℕ} {P : List (ColoredEdge m) → Prop}
    {h : Bool} {k : ℕ} {W : Fin L → Bool} {a b : Fin L} {n : ℕ} :
    Function.Bijective (appendLetterAssemble (P := P) (h := h) (k := k)
      (W := W) (a := a) (b := b) (n := n)) := by
  constructor
  · intro x y he
    have hw : x.2.1.val = y.2.1.val := congrArg (fun z => z.val.1.val) he
    have hv : x.2.2.val = y.2.2.val := congrArg (fun z => z.val.2) he
    have hc : x.1 = y.1 := walk_endpoint_unique x.2.1.property.2.1 (hw ▸ y.2.1.property.2.1)
    cases x with
    | mk c x =>
      cases y with
      | mk c' y =>
        dsimp at hc
        subst c'
        have hxy : x = y := Prod.ext (Subtype.ext hw) (Subtype.ext hv)
        subst y
        rfl
  · rintro ⟨⟨⟨w, hw⟩, e⟩, hn, ht⟩
    obtain ⟨c, hc, hv⟩ := (walk_append W a b w [e.val]).mp ht
    exact ⟨⟨c, ⟨w, by simpa using hn, hc, hw⟩, ⟨e, hv⟩⟩, rfl⟩

def appendLetterEquiv {m L : ℕ} (P : List (ColoredEdge m) → Prop) (h : Bool) (k : ℕ)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    WordSlice (fun p : {w // P w} × Letter m h k => p.1.val ++ [p.2.val]) W a b (n + 1) ≃
      Σ c : Fin L, WordFiber P W a c n × TransitionLetter m k h W c b :=
  (Equiv.ofBijective appendLetterAssemble appendLetterAssemble_bijective).symm

theorem card_appendLetter {m L : ℕ} (P : List (ColoredEdge m) → Prop) (h : Bool) (k : ℕ)
    (hk : k ≤ m) (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Nat.card (WordSlice (fun p : {w // P w} × Letter m h k => p.1.val ++ [p.2.val]) W a b (n + 1)) =
      ∑ c : Fin L, Nat.card (WordFiber P W a c n) * (m.choose k * cycleIndicator W h c b) := by
  rw [Nat.card_congr (appendLetterEquiv P h k W a b n)]
  simp only [Nat.card_sigma, Nat.card_prod, card_transitionLetter m k h hk]

instance {m L : ℕ} (P Q : List (ColoredEdge m) → Prop)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Finite (WordSlice (fun p : {w // P w} × {w // Q w} => p.1.val ++ p.2.val) W a b n) :=
  Finite.of_equiv _ (appendFiberEquiv P Q W a b n)

instance {m L : ℕ} (P : List (ColoredEdge m) → Prop) (h : Bool) (k : ℕ)
    (W : Fin L → Bool) (a b : Fin L) (n : ℕ) :
    Finite (WordSlice (fun p : {w // P w} × Letter m h k => p.1.val ++ [p.2.val]) W a b (n + 1)) :=
  Finite.of_equiv _ (appendLetterEquiv P h k W a b n).symm

end KroneckerAlgebraic
