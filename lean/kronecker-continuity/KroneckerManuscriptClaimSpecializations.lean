import KroneckerManuscriptProofDetails
import KroneckerUpperIntegerLimit
import KroneckerLatestPDFClaims
import KroneckerArbitraryCoverEmbeddingFull
import KroneckerRecolConcatenation
import KroneckerExchangeRepairCorrespondence
import KroneckerSplitFrameResults
import KroneckerCurrentDyckDefinitions
import KroneckerCurrentMechanicalNotation

/-! Geometric specializations for the manuscript.
Edge indices in Fin are zero-based. Boundary indices count completed edges. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KroneckerArbitraryCoverEmbeddingFull
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerProperBipartiteQuiver KroneckerTypedQuiverMaps KroneckerUniversalCoverWordIso

/-- Lemma 7.72. Pull the cover coloring back along the specified embedding. -/
def inducedColoring {T Q : Quiver} (p : Q.Covering K3) (f : T.Embedding Q) :
    Coloring T.toTyped where
  side v := (coloring p).side (f.vertex v)
  side_lt v := (coloring p).side_lt _
  color a := p.edge (f.edge a)
  source_side a := by
    rw [← f.map_source]
    exact (coloring p).source_side _
  target_side a := by
    rw [← f.map_target]
    exact (coloring p).target_side _
  source_injective a b hc hs := f.arrow_injective
    ((coloring p).source_injective (f.edge a) (f.edge b) hc
      ((f.map_source a).trans ((congrArg f.vertex hs).trans (f.map_source b).symm)))
  target_injective a b hc ht := f.arrow_injective
    ((coloring p).target_injective (f.edge a) (f.edge b) hc
      ((f.map_target a).trans ((congrArg f.vertex ht).trans (f.map_target b).symm)))

/-- Lemma 7.72 (`lem:cover-tree-embedding`, p. 155), claim (2).
Fullness on the image requires no prescribed colors or sides for the embedding. -/
theorem embedding_edge_image {T Q : Quiver} (hT : T.underlyingGraph.IsTree)
    (p : Q.Covering K3) (hp : p.IsUniversal) (f : T.Embedding Q) :
    Set.range f.edge = {a | Q.source a ∈ Set.range f.vertex ∧ Q.target a ∈ Set.range f.vertex} := by
  let F : QuiverMap T.toTyped Q.toTyped := ⟨f.vertex, f.edge, f.map_source, f.map_target⟩
  let root : T.Vert := Classical.choice hT.choose_spec.connected.nonempty
  have hf := embedding_full (inducedColoring p f) hT p hp F (fun _ => rfl) (fun _ => rfl) root
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨⟨T.source b,(f.map_source b).symm⟩,⟨T.target b,(f.map_target b).symm⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact hf a x y hx.symm hy.symm

end KroneckerArbitraryCoverEmbeddingFull

namespace KroneckerManuscriptShell
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerRecolConcatenation
open KroneckerColoring KroneckerColoredShell

/-- Definition 3.6. The ordered product of connected colored gradings at the prescribed component
surpluses. -/
def ComponentGradings (m : ℕ) : List (TNEPath × ℕ) → Type
  | [] => Unit
  | x :: xs => KroneckerNaturalPathGradings.ConnectedColorings m x.1 x.2 × ComponentGradings m xs

def componentSteps (xs : List (TNEPath × ℕ)) : List Bool := xs.flatMap fun x => x.1.steps

def componentColors {m : ℕ} : (xs : List (TNEPath × ℕ)) →
    ComponentGradings m xs → List (Palette m)
  | [], _ => []
  | x :: xs, a => List.ofFn ((paletteEquiv m x.1).symm a.1.val) ++ componentColors xs a.2

theorem componentColors_length {m : ℕ} (xs : List (TNEPath × ℕ)) (a : ComponentGradings m xs) :
    (componentColors xs a).length = (componentSteps xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [componentColors, List.length_append, List.length_ofFn, ih]
    simp only [componentSteps, List.flatMap_cons, List.length_append]

private theorem split_colors {α : Type} {a b c d : List α}
    (hl : a.length = c.length) (he : a ++ b = c ++ d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,he⟩
    | cons => simp at hl
  | cons x a ih =>
    cases c with
    | nil => simp at hl
    | cons y c =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨h,k⟩ := ih hl he.2
      exact ⟨congrArg₂ List.cons he.1 h,k⟩

/-- The copied palette splits at the fixed lengths, including length zero. -/
theorem componentColors_injective {m : ℕ} (xs : List (TNEPath × ℕ)) :
    Function.Injective (componentColors (m := m) xs) := by
  induction xs with
  | nil =>
    intro a b _
    exact Subsingleton.elim (α := Unit) a b
  | cons x xs ih =>
    intro a b h
    simp only [componentColors] at h
    obtain ⟨h₁,h₂⟩ := split_colors (by simp) h
    apply Prod.ext
    · exact Subtype.ext ((paletteEquiv m x.1).symm.injective (List.ofFn_injective h₁))
    · exact ih h₂

/-- Definition 3.6. Concatenation of the input paths with the origin of the first nonempty one. -/
def joinedPath (xs : List (TNEPath × ℕ)) : TNEPath :=
  xs.foldr (fun x tail => KroneckerPaperPaths.concat x.1 tail) KroneckerPaperPaths.empty

private theorem joined_steps (xs : List (TNEPath × ℕ)) :
    (joinedPath xs).steps = componentSteps xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (KroneckerPaperPaths.concat x.1 (joinedPath xs)).steps = componentSteps (x :: xs)
    rw [concat_steps, show componentSteps (x :: xs) = x.1.steps ++ componentSteps xs by
      simp only [componentSteps, List.flatMap_cons]]
    rw [ih]

/-- Definition 3.6. Concatenation of the input colored gradings in their prescribed order. -/
def joinGradings {m : ℕ} (xs : List (TNEPath × ℕ)) (a : ComponentGradings m xs) :
    ColoredGrading m (joinedPath xs) :=
  paletteEquiv m (joinedPath xs)
    (fromList (U := (joinedPath xs).steps) (componentColors xs a)
      (by rw [joined_steps]; exact componentColors_length xs a))

theorem joinGradings_injective {m : ℕ} (xs : List (TNEPath × ℕ)) :
    Function.Injective (joinGradings (m := m) xs) := by
  intro a b h
  unfold joinGradings at h
  have hc := congrArg List.ofFn ((paletteEquiv m (joinedPath xs)).injective h)
  rw [fromList_colors, fromList_colors] at hc
  exact componentColors_injective xs hc

/-- Definition 3.4. Definition 3.6. Paths, outer lengths, drains, and surpluses. -/
def AdmissibleComponents (m : ℕ) (xs : List (TNEPath × ℕ)) (u v ε : ℕ) : Prop :=
  3 ≤ m ∧ xs.length + 1 + ε ≤ m ∧ (1 ≤ u ∧ u ≤ m-1) ∧ (1 ≤ v ∧ v ≤ m-1) ∧
    ((xs.length ≤ 2 ∧ ε = 0) ∨ (xs.length = 1 ∧ ε = 1)) ∧ ε ≤ (xs.map Prod.snd).sum

/-- Definition 3.6. Both the path and its colored grading come from the factors. -/
def ShellRecolProduct (m : ℕ) (xs : List (TNEPath × ℕ)) (u v ε : ℕ)
    (h : AdmissibleComponents m xs u v ε) :
    ComponentGradings m xs → ColoredGrading m (path (joinedPath xs) u v) :=
  fun a => coloring (joinedPath xs) (joinGradings xs a).1 (joinGradings xs a).2
    u v xs.length ε (by have hm := h.1; have := h.2.2.1.2; omega)
    (by have := h.2.2.2.1.2; omega) h.2.1

open KroneckerExplicitShellCorrespondence KroneckerRecolShell

private theorem component_word {m d : ℕ} {X : TNEPath}
    (c : KroneckerNaturalPathGradings.ConnectedColorings m X d) :
    KroneckerStack.Connected m (gradedWord X c.val.1) d := by
  have hlegal : ∀ e ∈ gradedWord X c.val.1, e.grade ≤ m := by
    let t := (paletteEquiv m X).symm c.val
    have ht : gradedWord X c.val.1 = KroneckerWordCounts.pathWord X.steps t := by
      rw [← gradedWord_fromPalette X t, ← paletteEquiv_apply]
      simp only [t, Equiv.apply_symm_apply]
    rw [ht]
    exact word_grade_bounds (KroneckerWordCounts.pathShape X.steps) t
  rw [gradedWord_trace] at hlegal ⊢
  refine (KroneckerPaperConnected.connected_surplus_iff hlegal).mp ⟨c.property.1, ?_⟩
  have hs := c.property.2
  change KroneckerCompatibility.balance (geometricTrace c.val.1) X.steps.length - 1 =
    (d : ℤ) at hs
  omega

/-- Read the components in order, retaining the surplus of each factor. -/
private theorem component_words {m : ℕ} (xs : List (TNEPath × ℕ)) (a : ComponentGradings m xs) :
    ∃ ws : List (List KroneckerStack.Edge × ℕ),
      ws.map Prod.snd = xs.map Prod.snd ∧
      List.zipWith paint (componentSteps xs) (componentColors xs a) = ws.flatMap Prod.fst ∧
      ∀ w ∈ ws, KroneckerStack.Connected m w.1 w.2 := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨ws, hs, hw, hc⟩ := ih a.2
    refine ⟨(gradedWord x.1 a.1.val.1, x.2) :: ws, ?_, ?_, ?_⟩
    · simp only [List.map_cons, hs]
    · rw [show componentSteps (x :: xs) = x.1.steps ++ componentSteps xs by
            simp only [componentSteps, List.flatMap_cons],
          componentColors, List.zipWith_append (by simp), hw, ← word_zip, List.flatMap_cons]
      let t := (paletteEquiv m x.1).symm a.1.val
      have ht := gradedWord_fromPalette x.1 t
      rw [← paletteEquiv_apply] at ht
      simp only [t, Equiv.apply_symm_apply] at ht
      rw [ht]
    · intro w h
      rcases List.mem_cons.mp h with rfl | h
      · exact component_word a.1
      · exact hc w h

/-- Lemma 3.7, Claim 2. The shell of the ordered product is connected
and has the prescribed surplus, including the empty product and the unit drain. -/
theorem ShellRecolProduct_connected (m : ℕ) (xs : List (TNEPath × ℕ)) (u v ε : ℕ)
    (h : AdmissibleComponents m xs u v ε) (a : ComponentGradings m xs) :
    let y := ShellRecolProduct m xs u v ε h a
    ConnectedGrading y.1 ∧
      Surp (path (joinedPath xs) u v) y.1 = ((xs.map Prod.snd).sum : ℤ) - (ε : ℤ) := by
  obtain ⟨ws, hs, hw, hc⟩ := component_words xs a
  have hl : ws.length = xs.length := by simpa using congrArg List.length hs
  have he : gradedWord (joinedPath xs) (joinGradings xs a).1 = ws.flatMap Prod.fst := by
    rw [joinGradings, paletteEquiv_apply, gradedWord_fromPalette, fromList_word, joined_steps]
    exact hw
  have hadm : PathOutLenDrainSurp m ws u v ε := by
    unfold PathOutLenDrainSurp
    rw [hl, hs]
    exact h.2
  have hy := explicit_shell_connected m u v ε (joinedPath xs) (joinGradings xs a).1
    ws he h.1 h.2.2.1 h.2.2.2.1 hc (recolor_input hadm)
  rw [hl, hs] at hy
  exact hy

/-- Lemma 3.7, Claim 3, on the full ordered product. -/
theorem ShellRecolProduct_injective (m : ℕ) (xs : List (TNEPath × ℕ)) (u v ε : ℕ)
    (h : AdmissibleComponents m xs u v ε) :
    Function.Injective (ShellRecolProduct m xs u v ε h) := by
  intro a b he
  apply joinGradings_injective xs
  exact coloring_injective (joinedPath xs) u v xs.length ε
    (by have hm := h.1; have := h.2.2.1.2; omega)
    (by have := h.2.2.2.1.2; omega) h.2.1 he

end KroneckerManuscriptShell

namespace KroneckerNaturalPathGradings
open KroneckerPaperPaths
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex assignmentCount)

/-- Lemma 2.9, Claim 3. The count in the greedy criterion uses precisely
the smaller indices in the ordered vertical enumeration. -/
theorem recursive_precursor_indices {U : TNEPath} (g : Grading U)
    (p : Vertical U → Horizontal U) (hp : IsHPrecursor g p)
    {s : ℕ} (v : Fin s ≃ Vertical U)
    (hv : StrictMono (fun j => edgeIndex (v j).val)) :
    ∃ I : Fin s → Horizontal U, (∀ j, p (v j) = I j) ∧
      ∀ j, IsGreatest {i : ℕ | ∃ x : Horizontal U, i = edgeIndex x.val ∧
        i < edgeIndex (v j).val ∧ Nat.card {l : Fin s // l < j ∧ I l = x} < g x.val}
          (edgeIndex (I j).val) := by
  refine ⟨fun j => p (v j),fun _ => rfl,?_⟩
  intro j
  have hc (x : Horizontal U) :
      Nat.card {l : Fin s // l < j ∧ p (v l) = x} =
        assignmentCount p (edgeIndex (v j).val) x :=
    Nat.card_congr (v.subtypeEquiv
      (p := fun l => l < j ∧ p (v l) = x)
      (q := fun w => edgeIndex w.val < edgeIndex (v j).val ∧ p w = x)
      (fun l => and_congr (show l < j ↔ edgeIndex (v l).val < edgeIndex (v j).val from hv.lt_iff_lt.symm) Iff.rfl))
  have he : {i : ℕ | ∃ x : Horizontal U, i = edgeIndex x.val ∧
        i < edgeIndex (v j).val ∧ Nat.card {l : Fin s // l < j ∧ p (v l) = x} < g x.val} =
      {i : ℕ | ∃ x : Horizontal U, i = edgeIndex x.val ∧
        edgeIndex x.val < edgeIndex (v j).val ∧
        assignmentCount p (edgeIndex (v j).val) x < g x.val} := by
    ext i
    constructor
    · rintro ⟨x,rfl,h,k⟩
      exact ⟨x,rfl,h,by rwa [← hc]⟩
    · rintro ⟨x,rfl,h,k⟩
      exact ⟨x,rfl,h,by rwa [hc]⟩
  rw [he]
  exact hp (v j)

open KroneckerDyck

private theorem runs_ge_one {d₁ d₂ : ℕ} (hd : 0 < d₁) (hle : d₁ ≤ d₂) :
    (∀ j : ℕ, 1 ≤ runLength d₁ d₂ j) ∧
    (maximalDyckPath d₁ d₂).steps = (List.range d₁).flatMap
      (fun j => KroneckerStack.runShape (runLength d₁ d₂ j)) := by
  refine ⟨?_,maximalDyckPath_runs hd (hd.trans_le hle)⟩
  intro j
  have h : j*d₂/d₁ + 1 ≤ (j+1)*d₂/d₁ := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    simp only [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hle
  unfold runLength
  omega

open KroneckerManuscriptCanonicalFrame

/-- Lemma 2.30 (`lem:frame-run-positivity`, p. 26), Claim 2, and Lemma 2.33 (`lem:frame-shadow-position`, p. 31), Claim 1.
Here j is one less than the printed run number. -/
theorem positive_dyck_runs {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    (∀ j : ℕ, 1 ≤ runLength (FrameWidth a b) (FrameHeight a b) j ∧
      (runLength (FrameWidth a b) (FrameHeight a b) j : ℤ) =
        ⌊FrameSlope a b * ((j+1 : ℕ) : ℝ)⌋ - ⌊FrameSlope a b * (j : ℝ)⌋) ∧
    (maximalDyckPath (FrameWidth a b) (FrameHeight a b)).steps =
      (List.range (FrameWidth a b)).flatMap (fun j =>
        KroneckerStack.runShape (runLength (FrameWidth a b) (FrameHeight a b) j)) := by
  have hw : 0 < FrameWidth a b := lt_trans (by omega : 0 < a) (dimensions ha hab hc).1
  have hs : 1 ≤ FrameSlope a b := by
    rw [frameSlope_eq_general ha hab hc]
    exact KroneckerFrameLowerBoundary.frameSlope_ge_one a b _ (by omega) hab hw
  have hw' : (0 : ℝ) < FrameWidth a b := by exact_mod_cast hw
  have hle : FrameWidth a b ≤ FrameHeight a b := by
    unfold FrameSlope at hs
    have h := (le_div_iff₀ hw').mp hs
    rw [one_mul] at h
    exact_mod_cast h
  have runs := runs_ge_one hw hle
  exact ⟨fun j => ⟨runs.1 j,runLength_floor _ _ j⟩,runs.2⟩

/-- Lemma 2.33, Claim 2. The Fin bound supplies the upper endpoint. -/
theorem dyck_coordinate_ranges {d₁ d₂ : ℕ} :
    (∀ e : Horizontal (maximalDyckPath d₁ d₂), (pi e.val).val < d₁) ∧
    (∀ e : Vertical (maximalDyckPath d₁ d₂),
      d₁ ≤ (pi e.val).val ∧ (pi e.val).val < d₁+d₂) := by
  have hs (i : Edge (maximalDyckPath d₁ d₂)) :
      (maximalDyckPath d₁ d₂).steps.get i = decide (coord d₁ d₂ i.val < d₁) := by
    simp [maximalDyckPath, shapePrefix, KroneckerDyck.pathShape]
  constructor
  · intro e
    exact of_decide_eq_true ((hs _).symm.trans e.property)
  · intro e
    exact ⟨Nat.le_of_not_gt (of_decide_eq_false ((hs _).symm.trans e.property)), (pi e.val).isLt⟩

end KroneckerNaturalPathGradings

namespace KroneckerNaturalFrame
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerFrameIdentity

/-- Lemma 2.32, Claims 1(a)–1(e). The identity cut suffices, with one interval.
The edge subscript in the paper is the Fin value plus one. -/
theorem maximal_shadow_cut (p : Parameters) (g : ↥(TCG p.d₁ p.d₂ p.a p.b)) :
    let D := maximalDyckPath p.d₁ p.d₂
    ∃ (c : Fin D.steps.length) (η : Edge D ≃ Edge D) (r t : Edge D),
      (∀ j, (η j).val = (c.val + j.val) % D.steps.length) ∧ r.val < t.val ∧
      (∀ i j : Edge D, i.val ≤ j.val → ∀ k : Fin (cyclicLength (η i) (η j)),
        (cyclicIndex (η i) (η j) k).val = (c.val + (i.val+k.val)) % D.steps.length) ∧
      (∀ S, MaximalHShadowSubpath g.val S ↔ S = CyclicSubpath.mk (η r) (η t)) ∧
      ∀ j : Edge D, (j.val < r.val ∨ t.val < j.val) → g.val (edgeEquiv D (η j)) = 0 := by
  let S := initialShadow p
  refine ⟨S.first, Equiv.refl _, S.first, S.last, ?_, ?_, ?_, maximal_shadow_iff p g, ?_⟩
  · intro j
    change j.val = (0 + j.val) % _
    rw [Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
  · change 0 < p.a+p.b
    have := p.ha
    omega
  · intro i j _ k
    simpa only [Equiv.refl_apply, S, initialShadow, Nat.zero_add] using cyclicIndex_mod i j k
  · intro j hj
    apply zero_outside_initial p g
    intro he
    have hz := (cyclicSubpath_mem_iff _ S.first S.last _).mp he
    simp only [S, initialShadow, Equiv.refl_apply, Equiv.symm_apply_apply, cyclicLength,
      Nat.zero_le, ite_true, Nat.sub_zero] at hz hj
    omega

end KroneckerNaturalFrame

namespace KroneckerCurrentMechanicalNotation

/-- Lemma 5.4, Claim 3(c). Mrun is the integral upper bound of Definition 5.3. -/
theorem rational_floor_succ_le (m p q : ℕ) (h : (p : ℝ) / q < (Mrun m : ℝ)) :
    ⌊(p : ℝ) / q⌋ + 1 ≤ (Mrun m : ℤ) := by
  have hs := (Int.floor_le ((p : ℝ) / q)).trans_lt h
  have hk : ⌊(p : ℝ) / q⌋ < (Mrun m : ℤ) := by exact_mod_cast hs
  omega

end KroneckerCurrentMechanicalNotation

namespace KroneckerBalanceTraceCorrespondence
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerPaperTraceBridge
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerManuscriptExchangeDefinitions (BalState VDomain VStep HStep)

theorem connected_precursor {Y : TNEPath} (g : Grading Y) (hg : ConnectedGrading g) :
    ∃ p, IsHPrecursor g p := by
  obtain ⟨q,hq,_⟩ := hg
  apply (hPrecursor_exists_iff g).mpr
  change ∀ k ≤ Y.steps.length,
    KroneckerPredecessor.verticalCount (KroneckerPaperPathGradings.occurrenceWord (bounded g)) k ≤
    KroneckerPredecessor.horizontalGrade (KroneckerPaperPathGradings.occurrenceWord (bounded g)) k
  rw [geometricWord_eq]
  exact KroneckerPredecessor.valid_implies_prefix_inequalities _ q hq

def geometricState {Y : TNEPath} (g : Grading Y) (p : Vertical Y → Horizontal Y)
    (r : ℕ) (hr : r ≤ Y.steps.length) : BalState :=
  ⟨bBal g ⟨r,Nat.lt_succ_of_le hr⟩, BalList g p r⟩

theorem geometricState_eq {Y : TNEPath} (g : Grading Y) (p : Vertical Y → Horizontal Y)
    (hp : IsHPrecursor g p) (r : ℕ) (hr : r ≤ Y.steps.length) :
    geometricState g p r hr =
      boundaryState (geometricTrace g) Y.steps.length r (geometricPrecursor g p) := by
  unfold geometricState boundaryState
  rw [geometricBalList_by_index, geometricIndexBoundary_eq_occurrenceBoundary g p hp r hr]
  rfl

private theorem extend_cast {n : ℕ} {U V : KroneckerPredecessor.Word n} (h : U = V)
    (P : KroneckerPredecessor.Vertical U → KroneckerPredecessor.Horizontal U) (i : Fin n) :
    KroneckerPredecessor.extend V (castPrecursor h P) i =
    KroneckerPredecessor.extend U P i := by
  cases h
  rfl

theorem precursor_index {Y : TNEPath} (g : Grading Y) (p : Vertical Y → Horizontal Y)
    (v : Vertical Y) :
    (KroneckerPredecessor.extend (sample (geometricTrace g) Y.steps.length)
      (geometricPrecursor g p) ((edgeEquiv Y).symm v.val)).val = edgeIndex (p v).val := by
  unfold geometricPrecursor
  rw [extend_cast]
  let w := KroneckerPaperPathGradings.verticalEquiv (bounded g) v
  change (KroneckerPredecessor.extend _ _ w.val).val = _
  rw [KroneckerPredecessor.extend_vertical]
  simp only [w, KroneckerPaperPathGradings.predecessorOccurrences, Equiv.symm_apply_apply]
  rfl

theorem trace_at {Y : TNEPath} (g : Grading Y) (i : Edge Y) :
    geometricTrace g i.val = if Y.steps.get i then KroneckerStack.Edge.H (g (edgeEquiv Y i))
      else KroneckerStack.Edge.V (g (edgeEquiv Y i)) :=
  KroneckerPaperPathGradings.geometricTrace_edge (bounded g) i

/-- Lemma 9.3, Claim 1, including the initial boundary. -/
theorem geometric_horizontal {Y : TNEPath} (g : Grading Y) (hg : ConnectedGrading g)
    (p : Vertical Y → Horizontal Y) (hp : IsHPrecursor g p) (i : Edge Y)
    (hi : Y.steps.get i = true) :
    geometricState g p (i.val+1) i.isLt =
      HStep (g (edgeEquiv Y i)) (geometricState g p i.val i.isLt.le) := by
  obtain ⟨f,ht,_⟩ := KroneckerPaperExecutionTrace.nodeRun_guardedTrace
    (KroneckerPaperConnected.connected_nodeRun hg)
  rw [geometricState_eq g p hp, geometricState_eq g p hp]
  exact boundary_horizontal ht (geometricPrecursor_valid g p hp) i.isLt
    (by rw [trace_at g i, ite_eq_left hi])

/-- Lemma 9.3, Claims 2(a) and 2(b), at the geometric vertical edge v. -/
theorem geometric_vertical {Y : TNEPath} (g : Grading Y) (hg : ConnectedGrading g)
    (p : Vertical Y → Horizontal Y) (hp : IsHPrecursor g p) (v : Vertical Y) :
    let i := (edgeEquiv Y).symm v.val
    let z := geometricState g p i.val i.isLt.le
    (∃ L, BalList g p i.val = eBal g (p v).val :: L) ∧
      ∃ hd : VDomain (g v.val) z,
        geometricState g p (i.val+1) i.isLt = VStep (g v.val) ⟨z,hd⟩ := by
  let i := (edgeEquiv Y).symm v.val
  have hv : Y.steps.get i = false := v.property
  have he : geometricTrace g i.val = .V (g v.val) := by
    rw [trace_at g i, hv]
    simp [i]
  obtain ⟨f,ht,hguard⟩ := KroneckerPaperExecutionTrace.nodeRun_guardedTrace
    (KroneckerPaperConnected.connected_nodeRun hg)
  have h := boundary_vertical ht hguard (geometricPrecursor_valid g p hp) i.isLt he
  rw [← geometricState_eq g p hp i.val i.isLt.le,
    ← geometricState_eq g p hp (i.val+1) i.isLt, precursor_index g p v] at h
  exact h

end KroneckerBalanceTraceCorrespondence

namespace KroneckerShellTraceClaims
open KroneckerNaturalPathGradings KroneckerPaperPaths KroneckerPaperTraceBridge
open KroneckerBalanceTraceCorrespondence KroneckerShellBoundaryClaims
open KroneckerManuscriptShell KroneckerExplicitShellCorrespondence
open KroneckerManuscriptExchangeDefinitions (AdjShellExch)
open KroneckerExchangeRepairCorrespondence (sourceGrading)
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerPaperConnected (wordList connected_nodeRun nodeRun_connected)

theorem trace_copy_at {E F : ℕ → KroneckerStack.Edge} {n N : ℕ}
    (pre post : List KroneckerStack.Edge)
    (hw : wordList F N = pre ++ (wordList E n ++ post)) (k : ℕ) (hk : k < n) :
    F (pre.length + k) = E k := by
  have hl := congrArg List.length hw
  simp only [wordList,List.length_map,List.length_range',List.length_append] at hl
  have hi : pre.length + k < (wordList F N).length := by simpa [wordList] using
    (show pre.length + k < N by omega)
  have hj : k < (wordList E n).length := by simpa [wordList] using hk
  have he := congrArg (fun l : List KroneckerStack.Edge => l[pre.length + k]?) hw
  simp only [List.getElem?_eq_getElem hi, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj, Option.some.injEq] at he
  simpa [wordList] using he

theorem exchange_boundary_bounds (ξ : AdjShellExch) :
    ξ.u.val + 1 + 2 ≤ ξ.r ∧ ξ.r ≤ ξ.u.val + 1 + ξ.X.steps.length := by
  rw [ξ.source_steps]
  unfold AdjShellExch.r
  cases ξ.right <;> simp only [List.length_append,List.length_cons,List.length_nil,
    Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem shell_word (ξ : AdjShellExch) (f : Grading ξ.X) (c : ℕ) :
    wordList (geometricTrace (sourceGrading ξ f)) ξ.Y.steps.length =
      Shell [(wordList (geometricTrace f) ξ.X.steps.length,c)] (ξ.u.val+1) (ξ.v.val+1) 0 := by
  rw [← gradedWord_trace, ← gradedWord_trace]
  exact shell_encoding ξ.X f (ξ.u.val+1) (ξ.v.val+1) 0 (by omega)
    [(gradedWord ξ.X f,c)] (by simp)

private theorem geometric_debt_at {Y : TNEPath} (g : Grading Y)
    (p : Vertical Y → Horizontal Y) (hp : IsHPrecursor g p) (r : ℕ)
    (hr : r ≤ Y.steps.length)
    (x : KroneckerPredecessor.Horizontal (sample (geometricTrace g) Y.steps.length)) :
    ∃ e : Horizontal Y, edgeIndex e.val = x.val.val ∧
      Debt g p e r = (KroneckerPredecessor.Debt _ (geometricPrecursor g p) x r : ℤ) := by
  have hx := (geometric_horizontal_iff g x.val).mp x.property
  refine ⟨horizontalAt x.val hx, by simp [edgeIndex,horizontalAt], ?_⟩
  have he := geometric_occurrence_debt g p hp r hr x.val hx
  change KroneckerPredecessor.Debt _ (geometricPrecursor g p) x r = _ at he
  rw [he, Int.toNat_of_nonneg (debt_nonnegative g p hp _ r hr)]

/-- Lemma 9.6, Claim 1. The first copied edge and outer edge have zero-based
indices u+1 and 0. The bound on f is unnecessary for these debt identities. -/
theorem exchange_shell_debts (ξ : AdjShellExch) (f : Grading ξ.X) (hf : ConnectedGrading f) :
    let g := sourceGrading ξ f
    ∃ (p : Vertical ξ.Y → Horizontal ξ.Y) (a b : Horizontal ξ.Y),
      IsHPrecursor g p ∧ edgeIndex a.val = ξ.u.val + 1 + 1 ∧ edgeIndex b.val = 0 ∧
      1 ≤ Debt g p a ξ.r ∧ Debt g p b ξ.r = 1 := by
  let u := ξ.u.val + 1
  let v := ξ.v.val + 1
  let g := sourceGrading ξ f
  let E := geometricTrace f
  let F := geometricTrace g
  let n := ξ.X.steps.length
  let N := ξ.Y.steps.length
  let c := (KroneckerCompatibility.balance E n - 1).toNat
  let xs := [(wordList E n,c)]
  have hx : ∀ z ∈ xs, KroneckerStack.NodeRun z.1 z.2 := by
    intro z hz
    have hz' : z = (wordList E n,c) := List.mem_singleton.mp hz
    subst z
    exact connected_nodeRun hf
  have hw : wordList F N = Shell xs u v 0 := shell_word ξ f c
  have hg : ConnectedGrading g := by
    apply nodeRun_connected (c := (xs.map Prod.snd).sum - 0)
    change KroneckerStack.NodeRun (wordList F N) _
    rw [hw]
    exact KroneckerStack.shell_node u (v-1) 0 xs hx (Nat.zero_le _)
  obtain ⟨p,hp⟩ := connected_precursor g hg
  let P := geometricPrecursor g p
  have hP : KroneckerPredecessor.IsHorizontalPredecessor (sample F N) P :=
    geometricPrecursor_valid g p hp
  have hstart : boundaryIndex u xs 0 = u+1 := by simp [boundaryIndex]
  have hend : boundaryIndex u xs 1 = u+1+n := by simp [boundaryIndex,xs,wordList]
  have hN : u+1+n < N := hend ▸ (shell_prefix u v 0 xs hw 1).1
  have hr : u+2 ≤ ξ.r ∧ ξ.r ≤ u+n := exchange_boundary_bounds ξ
  have copy : ∀ k < n, F (u+1+k) = E k := by
    let pre : List KroneckerStack.Edge := .H (u+1) :: List.replicate u (.V 0)
    let post : List KroneckerStack.Edge := [.H (v-1)] ++
      List.replicate (v-1) (.V 0) ++ [.V 2]
    have hflat : wordList F N = pre ++ (wordList E n ++ post) := by
      rw [hw, Shell_eq]
      simp [pre,post,xs,List.append_assoc]
    intro k hk
    simpa only [pre,List.length_cons,List.length_replicate] using trace_copy_at pre post hflat k hk
  obtain ⟨q,hq,_,x,w,hn,hx0,hwlast⟩ := hf
  have hv := hn.end_vertical
  have hlast : w.val + 1 = n := hwlast
  let t : Fin N := ⟨u+1+w.val,by omega⟩
  have htv : ¬ KroneckerPredecessor.IsHorizontal (sample F N) t := by
    change ¬ KroneckerPredecessor.IsHorizontal (sample E n) w at hv
    unfold KroneckerPredecessor.IsHorizontal sample at hv ⊢
    simp only [t, copy w.val w.isLt]
    exact hv
  let z : KroneckerPredecessor.Vertical (sample F N) := ⟨t,htv⟩
  have hassign : (P z).val.val = u+1 := by
    have h := copied_precursor (E := E) (F := F) (r := u+1) q
      (KroneckerPredecessor.extend _ P) hq hP hN.le copy w hv
    change (KroneckerPredecessor.extend _ P z.val).val = u+1+(q w).val at h
    rw [KroneckerPredecessor.extend_vertical, hn.end_assigned, hx0, Nat.add_zero] at h
    exact h
  obtain ⟨_,_,_,y,_,hy,hy0,_⟩ := hg
  let b : KroneckerPredecessor.Horizontal (sample F N) := ⟨y,hy.start_horizontal⟩
  have hb : b.val.val = 0 := hy0
  have outer (i : ℕ) (hi : i ≤ xs.length) :
      KroneckerPredecessor.Debt _ P b (boundaryIndex u xs i) = 1 := by
    have h := (shell_boundary_claims u v 0 xs hx (Nat.zero_le _) hw P hP i hi).1 b
      (by rw [hb]; unfold boundaryIndex; omega)
    simpa only [hb, ite_true] using h
  have h₀ := outer 0 (Nat.zero_le _)
  have h₁ := outer 1 (by simp [xs])
  rw [hstart] at h₀
  rw [hend] at h₁
  have hz : ξ.r ≤ z.val.val := by change ξ.r ≤ u+1+w.val; omega
  obtain ⟨ha,hb'⟩ := interior_debts hP z b (by omega : u+1 ≤ ξ.r)
    (by omega : ξ.r ≤ u+1+n) hz h₀ h₁
  have hbound : ξ.r ≤ ξ.Y.steps.length := by change ξ.r ≤ N; omega
  obtain ⟨a,ia,da⟩ := geometric_debt_at g p hp ξ.r hbound (P z)
  obtain ⟨b',ib,db⟩ := geometric_debt_at g p hp ξ.r hbound b
  refine ⟨p,a,b',hp,ia.trans hassign,ib.trans hb,?_,?_⟩
  · rw [da]
    exact_mod_cast ha
  · rw [db]
    exact_mod_cast hb'

/-- In reverse horizontal order the first edge contributes the final entry.
A later horizontal of positive debt contributes at least one earlier entry. -/
private theorem balance_list_ends {Y : TNEPath} (g : Grading Y)
    (p : Vertical Y → Horizontal Y) (r : ℕ) (a b : Horizontal Y)
    (ha : 0 < edgeIndex a.val) (har : edgeIndex a.val < r) (hb : edgeIndex b.val = 0)
    (da : 1 ≤ Debt g p a r) (db : Debt g p b r = 1) :
    eBal g b.val = 1 ∧ ∃ z M, BalList g p r = z :: (M ++ [1]) := by
  classical
  let i := (edgeEquiv Y).symm a.val
  let j := (edgeEquiv Y).symm b.val
  change 0 < i.val at ha
  change i.val < r at har
  change j.val = 0 at hb
  have eb : eBal g b.val = 1 := by
    have ht := trace_at g j
    rw [show Y.steps.get j = true from b.property, ite_eq_left rfl, hb] at ht
    change KroneckerCompatibility.balance (geometricTrace g) (j.val+1) = 1
    rw [hb]
    simp [KroneckerCompatibility.balance, KroneckerCompatibility.walk, ht,
      KroneckerStack.Edge.credit]
  refine ⟨eb, ?_⟩
  let block := fun k : Fin Y.steps.length =>
    if hk : Y.steps.get k = true then
      let x := horizontalAt k hk
      List.replicate (Debt g p x r).toNat (eBal g x.val)
    else []
  have block_at (x : Horizontal Y) :
      block ((edgeEquiv Y).symm x.val) =
        List.replicate (Debt g p x r).toNat (eBal g x.val) := by
    have hx : horizontalAt ((edgeEquiv Y).symm x.val) x.property = x :=
      Subtype.ext ((edgeEquiv Y).apply_symm_apply _)
    simp only [block, dite_eq_left x.property, hx]
  have bj : block j = [1] := by
    rw [show block j = _ from block_at b, db, eb]
    rfl
  have bi : eBal g a.val ∈ block i := by
    rw [show block i = _ from block_at a]
    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  have hi : i ∈ (List.finRange Y.steps.length).take r := (mem_finRange_take i).mpr har
  obtain ⟨ks, hks⟩ : ∃ ks, (List.finRange Y.steps.length).take r = j :: ks := by
    have hn : 0 < ((List.finRange Y.steps.length).take r).length := by
      simp only [List.length_take, List.length_finRange]
      have := j.isLt
      omega
    have hj : ((List.finRange Y.steps.length).take r)[0] = j := by
      apply Fin.ext
      simp [List.getElem_take, hb]
    have hh := (List.getElem?_eq_getElem hn).trans (congrArg some hj)
    cases he : (List.finRange Y.steps.length).take r with
    | nil => simp [he] at hn
    | cons k ks =>
      have hkj : k = j := by simpa [he] using hh
      exact ⟨ks, by rw [hkj]⟩
  rw [hks] at hi
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hm : eBal g a.val ∈ ks.reverse.flatMap block :=
    List.mem_flatMap.mpr ⟨i, List.mem_reverse.mpr ((List.mem_cons.mp hi).resolve_left hne), bi⟩
  rw [geometricBalList_by_index]
  change ∃ z M, ((List.finRange Y.steps.length).take r).reverse.flatMap block = z :: (M ++ [1])
  rw [hks, List.reverse_cons, List.flatMap_append, List.flatMap_cons, bj,
    List.flatMap_nil, List.append_nil]
  cases he : ks.reverse.flatMap block with
  | nil => simp [he] at hm
  | cons z M => exact ⟨z, M, rfl⟩

/-- Lemma 9.6, Claim 1, second display, at the actual exchange boundary. -/
theorem exchange_shell_balance_list (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) :
    let g := sourceGrading ξ f
    ∃ (p : Vertical ξ.Y → Horizontal ξ.Y) (b : Horizontal ξ.Y) (a : ℤ) (L₀ : List ℤ),
      IsHPrecursor g p ∧ edgeIndex b.val = 0 ∧ BalList g p ξ.r = a :: L₀ ∧
      1 ≤ L₀.length ∧ L₀.getLast? = some (eBal g b.val) ∧ eBal g b.val = 1 := by
  obtain ⟨p, x, b, hp, ix, ib, dx, db⟩ := exchange_shell_debts ξ f hf
  have hr := (exchange_boundary_bounds ξ).1
  obtain ⟨eb, z, M, hM⟩ := balance_list_ends (sourceGrading ξ f) p ξ.r x b
    (by omega) (by omega) ib dx db
  exact ⟨p, b, z, M ++ [1], hp, ib, hM, by simp, by simp [eb], eb⟩

end KroneckerShellTraceClaims
