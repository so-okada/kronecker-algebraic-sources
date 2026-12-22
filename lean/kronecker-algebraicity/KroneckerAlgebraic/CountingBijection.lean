import KroneckerAlgebraic.CompletedDecomposition
/-! Color-preserving bijections for positive and zero root debt (Lemmas 3.36 and 3.37). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack

abbrev PartialWord (m j d : ℕ) :=
  {w : List (ColoredEdge m) // Partial m (w.map ColoredEdge.edge) j d}
abbrev ConnectedWord (m d : ℕ) :=
  {w : List (ColoredEdge m) // Connected m (w.map ColoredEdge.edge) d}
abbrev Letter (m : ℕ) (horizontal : Bool) (k : ℕ) :=
  {e : ColoredEdge m // e.edge = if horizontal then .H k else .V k}

abbrev RootData (m j d : ℕ) := {_e : Letter m true j // d = 0}
abbrev HorizontalData (m j d : ℕ) :=
  {_p : PartialWord m j (d - 1) × Letter m true 0 // 0 < d}
abbrev ChildData (m j d : ℕ) :=
  Σ bc : {bc : ℕ × ℕ // bc.1 + bc.2 + 1 = d},
    PartialWord m j bc.val.1 × ConnectedWord m bc.val.2
abbrev VerticalData (m j d : ℕ) :=
  Σ k : Fin (m + 1), PartialWord m (j + 1) (d + k.val) × Letter m false k.val
/-- Definition 3.28. Disjoint sum of the four extension domains for positive root debt. -/
abbrev PartialData (m j d : ℕ) :=
  RootData m j d ⊕ HorizontalData m j d ⊕ ChildData m j d ⊕ VerticalData m j d

/-- Definition 3.29. The colored word obtained by the root-debt extension map. -/
def partialDataWord {m j d : ℕ} : PartialData m j d → List (ColoredEdge m)
  | .inl e => [e.val.val]
  | .inr (.inl p) => p.val.1.val ++ [p.val.2.val]
  | .inr (.inr (.inl p)) => p.2.1.val ++ p.2.2.val
  | .inr (.inr (.inr p)) => p.2.1.val ++ [p.2.2.val]

def partialDataAssemble {m j d : ℕ} (hj : 0 < j) (p : PartialData m j d) :
    PartialWord m j d := by
  refine ⟨partialDataWord p, ?_⟩
  rcases p with e | p | p | p
  · simpa [partialDataWord, e.property, e.val.property] using
      partial_root hj (by simpa [e.val.property, Edge.grade] using e.val.val.legal)
  · simpa [partialDataWord, p.val.2.property, Nat.sub_add_cancel p.property] using
      partial_horizontal p.val.1.property
  · simpa [partialDataWord, p.1.property] using partial_child p.2.1.property p.2.2.property
  · simpa [partialDataWord, p.2.2.property] using
      partial_vertical p.2.1.property hj (Nat.le_of_lt_succ p.1.isLt)

theorem partialDataAssemble_surjective {m j d : ℕ} (hj : 0 < j) :
    Function.Surjective (partialDataAssemble (m := m) (d := d) hj) := by
  rintro ⟨w, hw⟩
  have hb := partial_iff_build.mp hw
  cases hb with
  | root e j he hj => exact ⟨.inl ⟨⟨e, he⟩, rfl⟩, rfl⟩
  | @horizontal w j b h e he =>
      refine ⟨.inr (.inl ⟨(⟨w, ?_⟩, ⟨e, he⟩), by omega⟩), rfl⟩
      simpa using h.sound
  | @child w v j b c h hc =>
      exact ⟨.inr (.inr (.inl ⟨⟨(b, c), rfl⟩, ⟨w, h.sound⟩, ⟨v, hc⟩⟩)), rfl⟩
  | @vertical w j d k h hj e he =>
      have hk : k ≤ m := by simpa [he, Edge.grade] using e.legal
      exact ⟨.inr (.inr (.inr ⟨⟨k, by omega⟩, ⟨w, h.sound⟩, ⟨e, he⟩⟩)), rfl⟩

/-- For a horizontal, child, or vertical root-debt extension, the pair of the shorter word and
the appended word. -/
def extensionWord {m j d : ℕ} :
    HorizontalData m j d ⊕ ChildData m j d ⊕ VerticalData m j d →
      List (ColoredEdge m) × List (ColoredEdge m)
  | .inl p => (p.val.1.val, [p.val.2.val])
  | .inr (.inl p) => (p.2.1.val, p.2.2.val)
  | .inr (.inr p) => (p.2.1.val, [p.2.2.val])

@[simp] theorem partialDataWord_inr {m j d : ℕ}
    (p : HorizontalData m j d ⊕ ChildData m j d ⊕ VerticalData m j d) :
    partialDataWord (.inr p) = (extensionWord p).1 ++ (extensionWord p).2 := by
  rcases p with p | p | p <;> rfl

theorem extensionWord_valid {m j d : ℕ}
    (p : HorizontalData m j d ⊕ ChildData m j d ⊕ VerticalData m j d) :
    (∃ k b, Partial m ((extensionWord p).1.map ColoredEdge.edge) k b) ∧
      RootPiece (extensionWord p).2 := by
  rcases p with p | p | p
  · exact ⟨⟨_, _, p.val.1.property⟩, Or.inl ⟨_, rfl, p.val.2.property⟩⟩
  · exact ⟨⟨_, _, p.2.1.property⟩, Or.inr (Or.inl ⟨_, p.2.2.property⟩)⟩
  · exact ⟨⟨_, _, p.2.1.property⟩, Or.inr (Or.inr ⟨_, _, rfl, p.2.2.property⟩)⟩

theorem extensionWord_injective {m j d : ℕ} :
    Function.Injective (extensionWord (m := m) (j := j) (d := d)) := by
  intro x y he
  have hw := congrArg Prod.fst he
  have hp := congrArg Prod.snd he
  rcases x with x | x | x <;> rcases y with y | y | y
  · have he' : x.val.2.val = y.val.2.val := by simpa [extensionWord] using hp
    have hw' : x.val.1.val = y.val.1.val := hw
    congr 1
    apply Subtype.ext
    exact Prod.ext (Subtype.ext hw') (Subtype.ext he')
  · have hl := connected_colored_length y.2.2.property
    have hp' : [x.val.2.val] = y.2.2.val := hp
    rw [← hp'] at hl
    simp at hl
  · have he' : x.val.2.val = y.2.2.val := by simpa [extensionWord] using hp
    have hh := x.val.2.property.symm.trans (he' ▸ y.2.2.property)
    contradiction
  · have hl := connected_colored_length x.2.2.property
    have hp' : x.2.2.val = [y.val.2.val] := hp
    rw [hp'] at hl
    simp at hl
  · have hw' : x.2.1.val = y.2.1.val := hw
    have hp' : x.2.2.val = y.2.2.val := hp
    have hb := (partial_indices_unique x.2.1.property (hw' ▸ y.2.1.property)).2
    have hc : x.1.val.2 = y.1.val.2 := by
      exact Option.some.inj (x.2.2.property.symm.trans (hp' ▸ y.2.2.property))
    have hi : x.1 = y.1 := Subtype.ext (Prod.ext hb hc)
    cases x with
    | mk i x =>
      cases y with
      | mk i' y =>
        dsimp at hi
        subst i'
        congr 3
        exact Prod.ext (Subtype.ext hw') (Subtype.ext hp')
  · have hl := connected_colored_length x.2.2.property
    have hp' : x.2.2.val = [y.2.2.val] := hp
    rw [hp'] at hl
    simp at hl
  · have he' : x.2.2.val = y.val.2.val := by simpa [extensionWord] using hp
    have hh := x.2.2.property.symm.trans (he' ▸ y.val.2.property)
    contradiction
  · have hl := connected_colored_length y.2.2.property
    have hp' : [x.2.2.val] = y.2.2.val := hp
    rw [← hp'] at hl
    simp at hl
  · have hw' : x.2.1.val = y.2.1.val := hw
    have hp' : x.2.2.val = y.2.2.val := by simpa [extensionWord] using hp
    have hi : x.1 = y.1 := by
      apply Fin.ext
      have hh := x.2.2.property.symm.trans (hp' ▸ y.2.2.property)
      simpa using hh
    cases x with
    | mk i x =>
      cases y with
      | mk i' y =>
        dsimp at hi
        subst i'
        congr 3
        exact Prod.ext (Subtype.ext hw') (Subtype.ext hp')

theorem partialDataWord_injective {m j d : ℕ} :
    Function.Injective (partialDataWord (m := m) (j := j) (d := d)) := by
  intro x y he
  rcases x with x | x <;> rcases y with y | y
  · have hh : x.val.val = y.val.val := by simpa [partialDataWord] using he
    exact congrArg Sum.inl (Subtype.ext (Subtype.ext hh))
  · obtain ⟨⟨k, b, hw⟩, hp⟩ := extensionWord_valid y
    have he' : [x.val.val] = (extensionWord y).1 ++ (extensionWord y).2 := by
      rw [partialDataWord_inr] at he
      exact he
    have hwlen := partial_balance_lt_length hw
    have hplen := List.length_pos_iff.mpr (rootPiece_ne_nil hp)
    have hl := congrArg List.length he'
    simp only [List.length_map, List.length_singleton, List.length_append] at hwlen hl
    omega
  · obtain ⟨⟨k, b, hw⟩, hp⟩ := extensionWord_valid x
    have he' : (extensionWord x).1 ++ (extensionWord x).2 = [y.val.val] := by
      rw [partialDataWord_inr] at he
      exact he
    have hwlen := partial_balance_lt_length hw
    have hplen := List.length_pos_iff.mpr (rootPiece_ne_nil hp)
    have hl := congrArg List.length he'
    simp only [List.length_map, List.length_singleton, List.length_append] at hwlen hl
    omega
  · obtain ⟨⟨k, b, hw⟩, hp⟩ := extensionWord_valid x
    obtain ⟨⟨l, c, hv⟩, hq⟩ := extensionWord_valid y
    have he' : (extensionWord x).1 ++ (extensionWord x).2 =
        (extensionWord y).1 ++ (extensionWord y).2 := by
      simpa only [partialDataWord_inr] using he
    obtain ⟨h1, h2⟩ := partial_append_piece_unique hw hv hp hq he'
    exact congrArg Sum.inr (extensionWord_injective (Prod.ext h1 h2))

/-- Lemma 3.36. The colored counting bijection for positive root debt. -/
def partialEquiv (m j d : ℕ) (hj : 0 < j) : PartialData m j d ≃ PartialWord m j d :=
  Equiv.ofBijective (partialDataAssemble hj)
    ⟨fun _ _ h => partialDataWord_injective (congrArg Subtype.val h),
      partialDataAssemble_surjective hj⟩

def completedDataWord {m d : ℕ} (p : VerticalData m 0 d) : List (ColoredEdge m) :=
  p.2.1.val ++ [p.2.2.val]

def completedDataAssemble {m d : ℕ} (p : VerticalData m 0 d) : ConnectedWord m d :=
  ⟨completedDataWord p, by
    simpa [completedDataWord, p.2.2.property] using
      partial_complete p.2.1.property (Nat.le_of_lt_succ p.1.isLt)⟩

theorem completedDataWord_injective {m d : ℕ} :
    Function.Injective (completedDataWord (m := m) (d := d)) := by
  intro x y he
  have hl := congrArg List.length he
  simp only [completedDataWord, List.length_append, List.length_singleton] at hl
  have hs := List.append_inj he (by omega : x.2.1.val.length = y.2.1.val.length)
  have hp : x.2.2.val = y.2.2.val := by simpa using hs.2
  have hk : x.1 = y.1 := by
    apply Fin.ext
    have hh := x.2.2.property.symm.trans (hp ▸ y.2.2.property)
    simpa using hh
  cases x with
  | mk i x =>
    cases y with
    | mk i' y =>
      dsimp at hk
      subst i'
      exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext hs.1) (Subtype.ext hp))

theorem completedDataAssemble_surjective {m d : ℕ} :
    Function.Surjective (completedDataAssemble (m := m) (d := d)) := by
  rintro ⟨w, hw⟩
  obtain ⟨pre, e, k, rfl, he, hp⟩ := connected_iff_partial_last.mp hw
  have hk : k ≤ m := by simpa [he, Edge.grade] using e.legal
  exact ⟨⟨⟨k, by omega⟩, ⟨pre, hp⟩, ⟨e, he⟩⟩, rfl⟩

/-- Lemma 3.37. The colored counting bijection for root debt zero. -/
def completedEquiv (m d : ℕ) : VerticalData m 0 d ≃ ConnectedWord m d :=
  Equiv.ofBijective completedDataAssemble
    ⟨fun _ _ h => completedDataWord_injective (congrArg Subtype.val h),
      completedDataAssemble_surjective⟩

/-- Any condition on the encoded word, including its length and cycle endpoints,
restricts the bijection for positive root debt. -/
def partialEquivOn (m j d : ℕ) (hj : 0 < j)
    (S : List (ColoredEdge m) → Prop) :
    {p : PartialData m j d // S (partialDataWord p)} ≃
      {w : PartialWord m j d // S w.val} :=
  (partialEquiv m j d hj).subtypeEquiv (fun _ => Iff.rfl)

def completedEquivOn (m d : ℕ) (S : List (ColoredEdge m) → Prop) :
    {p : VerticalData m 0 d // S (completedDataWord p)} ≃
      {w : ConnectedWord m d // S w.val} :=
  (completedEquiv m d).subtypeEquiv (fun _ => Iff.rfl)

theorem partial_count_eq (m j d : ℕ) (hj : 0 < j)
    (S : List (ColoredEdge m) → Prop) :
    Nat.card {w : PartialWord m j d // S w.val} =
      Nat.card {p : PartialData m j d // S (partialDataWord p)} :=
  (Nat.card_congr (partialEquivOn m j d hj S)).symm

theorem completed_count_eq (m d : ℕ) (S : List (ColoredEdge m) → Prop) :
    Nat.card {w : ConnectedWord m d // S w.val} =
      Nat.card {p : VerticalData m 0 d // S (completedDataWord p)} :=
  (Nat.card_congr (completedEquivOn m d S)).symm

end KroneckerAlgebraic
