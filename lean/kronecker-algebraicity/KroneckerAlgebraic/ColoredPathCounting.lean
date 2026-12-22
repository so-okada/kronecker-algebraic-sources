import KroneckerAlgebraic.CycleWalks
import KroneckerWordCounts
/-! Colored words and continuity path colorings in §§2 and 4, including the counts of Lemma 4.10. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack KroneckerColoring KroneckerWordCounts

/-- Retain both the grade and its binomial color. -/
def paintColored {m : ℕ} (h : Bool) (x : Palette m) : ColoredEdge m :=
  coloredAlphabetEquiv m ⟨h, x⟩

@[simp] theorem paintColored_edge {m : ℕ} (h : Bool) (x : Palette m) :
    (paintColored h x).edge = paint h x := by cases h <;> rfl

@[simp] theorem paintColored_orientation {m : ℕ} (h : Bool) (x : Palette m) :
    (paintColored h x).edge.isHorizontal = h := by simp

@[simp] theorem alphabet_orientation {m : ℕ} (e : ColoredEdge m) :
    ((coloredAlphabetEquiv m).symm e).1 = e.edge.isHorizontal := by
  rcases e with ⟨e, he, c⟩
  cases e <;> rfl

/-- Definitions 2.1 and 2.2(2), p. 3. Translation preserves the direction list `U`
(`false` for `N`, `true` for `E`). For `k = i.val + 1`, `U[i]` is the direction of the
sole edge `Uₖ` of `U[k-1,k]`, and `g i` gives its grade and zero-based color index. -/
def coloredPath {m : ℕ} (U : List Bool) (g : Coloring m U.length) : List (ColoredEdge m) :=
  List.ofFn fun i : Fin U.length => paintColored U[i] (g i)

@[simp] theorem coloredPath_length {m : ℕ} (U : List Bool) (g : Coloring m U.length) :
    (coloredPath U g).length = U.length := by simp [coloredPath]

@[simp] theorem coloredPath_orientation {m : ℕ} (U : List Bool) (g : Coloring m U.length) :
    (coloredPath U g).map (fun e => e.edge.isHorizontal) = U := by
  simp [coloredPath, List.map_ofFn, Function.comp_def]

theorem coloredPath_edges {m : ℕ} (U : List Bool) (g : Coloring m U.length) :
    (coloredPath U g).map ColoredEdge.edge = pathWord U g := by
  simp [coloredPath, pathWord, word, pathShape, List.map_ofFn, Function.comp_def]

theorem coloredPath_injective {m : ℕ} (U : List Bool) :
    Function.Injective (coloredPath (m := m) U) := by
  intro g h he
  have he' := List.ofFn_inj.mp he
  funext i
  have hi := (coloredAlphabetEquiv m).injective (congrFun he' i)
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hi

theorem coloredPath_surjective {m : ℕ} (U : List Bool) (w : List (ColoredEdge m))
    (hw : w.map (fun e => e.edge.isHorizontal) = U) : ∃ g, coloredPath U g = w := by
  have hl : w.length = U.length := by simpa using congrArg List.length hw
  let g : Coloring m U.length := fun i =>
    ((coloredAlphabetEquiv m).symm (w[i.val]'(by omega))).2
  refine ⟨g, List.ext_getElem (by simp [hl]) ?_⟩
  intro i hi hi'
  have hiU : i < U.length := by omega
  have ho : w[i].edge.isHorizontal = U[i] := by
    have h := congrArg (fun v : List Bool => v[i]?) hw
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hiU, Option.map_some, Option.some.injEq] using h
  simp only [coloredPath, List.getElem_ofFn, g, paintColored]
  change (coloredAlphabetEquiv m) ⟨U[i], ((coloredAlphabetEquiv m).symm w[i]).2⟩ = w[i]
  rw [← ho, ← alphabet_orientation]
  exact (coloredAlphabetEquiv m).apply_symm_apply _

/-- Definitions 2.4 and 2.32. For a fixed direction list, a colored grading and its
colored word determine each other. When `U = []`, the unique map `Fin 0 → Palette m`
encodes the uniquely determined grading and color function on the empty path.
Definition 2.4(2)(b), p. 5, writes both as `∅`. -/
def coloredPathEquiv (m : ℕ) (U : List Bool) :
    Coloring m U.length ≃ {w : List (ColoredEdge m) //
      w.map (fun e => e.edge.isHorizontal) = U} :=
  Equiv.ofBijective (fun g => ⟨coloredPath U g, coloredPath_orientation U g⟩)
    ⟨fun _ _ h => coloredPath_injective U (congrArg Subtype.val h), by
      rintro ⟨w, hw⟩
      obtain ⟨g, hg⟩ := coloredPath_surjective U w hw
      exact ⟨g, Subtype.ext hg⟩⟩

/-- Definition 2.16, pp. 9–10. The coloring equivalence preserves connectivity and
surplus. The node balance condition (2.17) compares the balance after each vertical
edge with the balance after the root of its owner. -/
def connectedPathEquiv (m d : ℕ) (U : List Bool) :
    ConnectedColorings m U d ≃ {w : List (ColoredEdge m) //
      w.map (fun e => e.edge.isHorizontal) = U ∧ Connected m (w.map ColoredEdge.edge) d} :=
  Equiv.ofBijective (fun g => ⟨coloredPath U g.val,
    coloredPath_orientation U g.val, by rw [coloredPath_edges]; exact g.property⟩)
    ⟨by
      intro g h he
      exact Subtype.ext (coloredPath_injective U (congrArg Subtype.val he)), by
      rintro ⟨w, hw, hc⟩
      obtain ⟨g, hg⟩ := coloredPath_surjective U w hw
      refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
      rwa [← hg, coloredPath_edges] at hc⟩

theorem rDebtCount_at_endpoint {L : ℕ} (m d n : ℕ) (W : Fin L → Bool) (a : Fin L) :
    rDebtCount m 0 W a (cycleAdvance a n) n d = pathCount m (cycleShape W a n) d := by
  unfold rDebtCount pathCount
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight fun w => ?_).trans (connectedPathEquiv m d _).symm
  simp only [IsRDebtColGrPath, ↓reduceIte, walk_iff_shape]
  constructor
  · rintro ⟨hl, ⟨hs, _⟩, hc⟩
    exact ⟨by simpa [hl] using hs, hc⟩
  · rintro ⟨hs, hc⟩
    have hl : w.length = n := by simpa using congrArg List.length hs
    exact ⟨hl, ⟨by simpa [hl] using hs, by rw [hl]⟩, hc⟩

theorem rDebtCount_closed_zero {m L n d : ℕ} (hL : 0 < L) (W : Fin L → Bool)
    (hn : ¬ L ∣ n) : rDebtCount m 0 W ⟨0, hL⟩ ⟨0, hL⟩ n d = 0 := by
  have : IsEmpty (RDebtColGrPathWords m 0 d W ⟨0, hL⟩ ⟨0, hL⟩ n) := ⟨by
    intro w
    exact hn (w.property.1 ▸ walk_zero_dvd hL W w.property.2.1)⟩
  simp [rDebtCount, Nat.card_eq_fintype_card]

end KroneckerAlgebraic
