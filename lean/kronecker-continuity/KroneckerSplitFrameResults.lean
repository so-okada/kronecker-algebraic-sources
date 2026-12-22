import KroneckerManuscriptRun
import KroneckerCurrentDyckDefinitions
import KroneckerCurrentShadowDefinitions

/-! The run length and Euler identity, followed by the natural-valued geometric
restriction equivalence and maximal-shadow decomposition of Lemma 2.34 (`lem:frame-grading-bijection`, p. 34) and Lemma 2.32 (`lem:frame-shadow-decomposition`, p. 27).
The frame results use direct positioning and introduce no external input. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerSplitFrameResults
open KroneckerPaperPaths KroneckerNaturalPathGradings
open KroneckerFrameIdentity KroneckerFrameBadDensity KroneckerFrameWord
open KroneckerFramePrefix KroneckerMechanicalWords

open KroneckerManuscriptRun

theorem first_runs_vertical_count (a b d₁ : ℕ) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d₁) :
    ((runLengths a b d₁).take a).sum = b-1 :=
  KroneckerManuscriptRun.first_runs_vertical_count a b d₁ ha hb hd

theorem counting_colored_gradings (p : Parameters) :
    (connectedCount p.m (calU p.a p.b p.d₁) 0 : ℤ) =
      (p.m : ℤ) * KroneckerManuscriptTarget.euler
        (KroneckerScopedCanonicalPublishedEuler.family KroneckerReadableMain.geometry)
        p.m p.a p.b :=
  KroneckerManuscriptRun.counting_colored_gradings p

end KroneckerSplitFrameResults
#print axioms KroneckerSplitFrameResults.first_runs_vertical_count
#print axioms KroneckerSplitFrameResults.counting_colored_gradings

namespace KroneckerNaturalFrame
open KroneckerPaperPaths KroneckerNaturalPathGradings
open KroneckerFrameIdentity KroneckerSourceNaturalGradings
open KroneckerCompatibility KroneckerColoring KroneckerWeights
open KroneckerSourceGradingDictionary
open scoped BigOperators

/-- Connected natural grades on a finite word, with surplus zero. -/
def ConnectedZero {n : ℕ} (shape : ℕ → Bool) (g : Fin n → ℕ) : Prop :=
  KroneckerPaperConnected.Connected (naturalTrace shape g) n ∧
    balance (naturalTrace shape g) n = 1

def restrictGrades {n k : ℕ} (g : Fin (n+k) → ℕ) : Fin n → ℕ :=
  fun i => g (i.castAdd k)

def extendGrades {n : ℕ} (k : ℕ) (g : Fin n → ℕ) : Fin (n+k) → ℕ :=
  Fin.append g (fun _ => 0)

@[simp] theorem restrict_extend {n : ℕ} (k : ℕ) (g : Fin n → ℕ) :
    restrictGrades (extendGrades k g) = g := by
  funext i
  simp [restrictGrades, extendGrades]

theorem naturalTrace_grades {m n : ℕ} (shape : ℕ → Bool) (c : Coloring m n) :
    naturalTrace shape (fun i => grade (c i)) = trace shape c := by
  rw [trace_eq_raw_grades]
  rfl

theorem connectedZero_coloring {m n : ℕ} (shape : ℕ → Bool) (c : Coloring m n) :
    ConnectedZero shape (fun i => grade (c i)) ↔
      KroneckerStack.Connected m (word shape c) 0 := by
  have hw : KroneckerPaperConnected.wordList (trace shape c) n = word shape c := by
    rw [word_eq_segment]
    exact KroneckerPaperExecutionTrace.orderedList_eq_segment _ _ _
  have h := KroneckerPaperConnected.connected_surplus_iff
    (E := trace shape c) (n := n) (m := m) (c := 0)
    (by rw [hw]; exact word_grade_bounds shape c)
  simpa only [ConnectedZero, naturalTrace_grades, Nat.cast_zero, zero_add, hw] using h

theorem extendGrades_tight {n k a b : ℕ} (shape : ℕ → Bool)
    (hh : HEdges shape n = (a : ℤ)+1) (hv : VEdges shape n = b)
    (g : Fin n → ℕ) (hg : ConnectedZero shape g) :
    NaturalTight shape a b (extendGrades k g) := by
  let c := representative (encode g)
  have hc : KroneckerStack.Connected (capacity g) (word shape c) 0 :=
    (connectedZero_coloring shape c).mp hg
  have ht := (KroneckerTight.connected_extends (k := k) shape a b hh hv hc).1
  have hn := (colored_tight_iff shape (a : ℤ) (b : ℤ) (extend k c)).mp ht
  have he : (fun i => grade (extend k c i)) = extendGrades k g := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [extend, extendGrades, c, representative, encode, KroneckerColoring.grade]
    · intro j; simp [extend, extendGrades]
  change NaturalTight shape a b (fun i => grade (extend k c i)) at hn
  rwa [he] at hn

theorem restrictGrades_connected (p : Parameters)
    (g : Fin (ambientLength p) → ℕ)
    (hg : NaturalTight (frameShape p) p.a p.b g) :
    ConnectedZero (frameShape p) (restrictGrades (n := frameLength p) g) := by
  let c := representative (cap hg)
  have ht := (source_tight_iff_representative (frameShape p) p.a p.b (cap hg)).mp
    (cap_tight hg)
  have hp := KroneckerDirectCoprimePosition.tight_position
    (by have := p.ha; have := p.hd₁; omega)
    (by have := p.hab; have := p.hd₂; omega)
    p.length_eq p.hd₁ p.hd₂ p.determinant c ht
  have hz : ZeroOutside (n := frameLength p) c := by
    intro j
    have h := hp.2 (Fin.natAdd (frameLength p) j).val (by simp [frameLength])
      (Fin.natAdd (frameLength p) j).isLt
    rwa [trace_before _ _ _ (Fin.natAdd _ j).isLt, paint_grade] at h
  have hh := KroneckerDyck.frame_edge_counts
    (by have := p.ha; have := p.hd₁; omega)
    (by have := p.hab; have := p.hd₂; omega) p.determinant
  have hc := KroneckerTight.located_restricts (n := frameLength p) (k := p.k)
    (frameShape p) p.a p.b hh.1 ⟨ht, hp.1, hz⟩
  exact (connectedZero_coloring (frameShape p) (restrict c)).mpr hc

theorem extend_restrict_tight (p : Parameters)
    (g : Fin (ambientLength p) → ℕ)
    (hg : NaturalTight (frameShape p) p.a p.b g) :
    extendGrades p.k (restrictGrades (n := frameLength p) g) = g := by
  have hp := KroneckerDirectCoprimePosition.natural_tight_position
    (by have := p.ha; have := p.hd₁; omega)
    (by have := p.hab; have := p.hd₂; omega)
    p.length_eq p.hd₁ p.hd₂ p.determinant g hg
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp [extendGrades, restrictGrades]
  · intro j
    have hz := hp.2 (Fin.natAdd (frameLength p) j).val (by simp [frameLength])
      (Fin.natAdd (frameLength p) j).isLt
    rw [natural_trace_before] at hz
    have he : g (Fin.natAdd (frameLength p) j) = 0 := by
      split_ifs at hz <;> exact hz
    simpa [extendGrades] using he.symm

/-- Restriction and zero extension on natural-valued occurrence gradings. -/
def occurrenceEquiv (p : Parameters) :
    {g : Fin (ambientLength p) → ℕ // NaturalTight (frameShape p) p.a p.b g} ≃
      {g : Fin (frameLength p) → ℕ // ConnectedZero (frameShape p) g} where
  toFun g := ⟨restrictGrades g.val, restrictGrades_connected p g.val g.property⟩
  invFun g := ⟨extendGrades p.k g.val, extendGrades_tight (frameShape p)
    (KroneckerDyck.frame_edge_counts
      (by have := p.ha; have := p.hd₁; omega)
      (by have := p.hab; have := p.hd₂; omega) p.determinant).1
    (KroneckerDyck.frame_edge_counts
      (by have := p.ha; have := p.hd₁; omega)
      (by have := p.hab; have := p.hd₂; omega) p.determinant).2 g.val g.property⟩
  left_inv g := Subtype.ext (extend_restrict_tight p g.val g.property)
  right_inv g := Subtype.ext (restrict_extend p.k g.val)

end KroneckerNaturalFrame

namespace KroneckerNaturalFrame
open KroneckerPaperPaths KroneckerNaturalPathGradings
open KroneckerFrameIdentity KroneckerSourceNaturalGradings KroneckerManuscriptRun

/-- Index a geometric grading by its edge occurrences, without a grade bound. -/
def indexEquiv (P : TNEPath) (n : ℕ) (hn : P.steps.length = n) :
    Grading P ≃ (Fin n → ℕ) where
  toFun g i := g (edgeEquiv P (Fin.cast hn.symm i))
  invFun g e := g (Fin.cast hn ((edgeEquiv P).symm e))
  left_inv g := by funext e; simp
  right_inv g := by funext i; simp

theorem geometricTrace_index (P : TNEPath) (n : ℕ) (hn : P.steps.length = n)
    (shape : ℕ → Bool)
    (hs : ∀ i : Fin n, P.steps[i.val]'(by have := i.isLt; omega) = shape i.val)
    (g : Grading P) :
    geometricTrace g = naturalTrace shape (indexEquiv P n hn g) := by
  subst n
  funext j
  unfold geometricTrace naturalTrace
  by_cases h : P.steps.length = 0
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h]
    have hj := Nat.mod_lt j (Nat.pos_of_ne_zero h)
    have he := hs ⟨j % P.steps.length, hj⟩
    have he' : KroneckerWordCounts.pathShape P.steps (j % P.steps.length) =
        shape (j % P.steps.length) := by
      simpa [KroneckerWordCounts.pathShape, List.getD, hj] using he
    simp only [he', indexEquiv, Equiv.coe_fn_mk, Fin.cast_refl, id_eq]

theorem ambient_length (p : Parameters) :
    (maximalDyckPath p.d₁ p.d₂).steps.length = ambientLength p := by
  simpa [maximalDyckPath, KroneckerDyck.shapePrefix] using p.length_eq.symm

theorem frame_steps (p : Parameters) :
    (calU p.a p.b p.d₁).steps =
      KroneckerDyck.shapePrefix (frameShape p) (frameLength p) :=
  KroneckerConditionalEulerLower.literal_frame_shape p

theorem frame_length (p : Parameters) :
    (calU p.a p.b p.d₁).steps.length = frameLength p := by
  rw [frame_steps]; simp [KroneckerDyck.shapePrefix]

def ambientIndex (p : Parameters) :=
  indexEquiv (maximalDyckPath p.d₁ p.d₂) (ambientLength p) (ambient_length p)
def frameIndex (p : Parameters) :=
  indexEquiv (calU p.a p.b p.d₁) (frameLength p) (frame_length p)

theorem ambient_trace (p : Parameters) (g : Grading (maximalDyckPath p.d₁ p.d₂)) :
    geometricTrace g = naturalTrace (frameShape p) (ambientIndex p g) := by
  apply geometricTrace_index
  intro i
  simp [maximalDyckPath, KroneckerDyck.shapePrefix, frameShape]

theorem frame_trace (p : Parameters) (g : Grading (calU p.a p.b p.d₁)) :
    geometricTrace g = naturalTrace (frameShape p) (frameIndex p g) := by
  apply geometricTrace_index
  intro i
  simp only [frame_steps, KroneckerDyck.shapePrefix, List.getElem_ofFn]

theorem ambient_tight_iff (p : Parameters)
    (g : Grading (maximalDyckPath p.d₁ p.d₂)) :
    g ∈ TCG p.d₁ p.d₂ p.a p.b ↔
      NaturalTight (frameShape p) p.a p.b (ambientIndex p g) := by
  rw [mem_TCG_det_negative_one g (by have := p.determinant; omega)]
  change (KroneckerSourceCompatibility.Cyclic (geometricTrace g) _ ∧
    KroneckerSourceIntervalCounts.hWeight (geometricTrace g) 0 _ = _ ∧
    KroneckerSourceIntervalCounts.vWeight (geometricTrace g) 0 _ = _ ∧
    KroneckerSourceHorizontalShadow.Support (geometricTrace g) _) ↔ _
  rw [ambient_trace, ambient_length]
  rfl

theorem frame_connected_iff (p : Parameters) (g : Grading (calU p.a p.b p.d₁)) :
    (ConnectedGrading g ∧ Surp _ g = 0) ↔
      ConnectedZero (frameShape p) (frameIndex p g) := by
  unfold ConnectedGrading Surp bBal ConnectedZero
  simp only [frame_trace, frame_length, sub_eq_zero]

/-- Lemma 2.34 (`lem:frame-grading-bijection`, p. 34): natural-valued geometric restriction and zero extension. -/
def gradingEquiv (p : Parameters) :
    ↥(TCG p.d₁ p.d₂ p.a p.b) ≃
      {g : Grading (calU p.a p.b p.d₁) // ConnectedGrading g ∧ Surp _ g = 0} :=
  ((ambientIndex p).subtypeEquiv (ambient_tight_iff p)).trans
    ((occurrenceEquiv p).trans
      ((frameIndex p).subtypeEquiv (frame_connected_iff p)).symm)

end KroneckerNaturalFrame

namespace KroneckerNaturalFrame
open KroneckerPaperPaths KroneckerNaturalPathGradings
open KroneckerFrameIdentity KroneckerManuscriptRun

/-- The geometric inclusion of the initial frame into the ambient Dyck path. -/
def frameInclusion (p : Parameters) (e : GeomEdge (calU p.a p.b p.d₁)) :
    GeomEdge (maximalDyckPath p.d₁ p.d₂) :=
  edgeEquiv _ (Fin.cast (ambient_length p).symm
    ((Fin.cast (frame_length p) ((edgeEquiv _).symm e)).castAdd p.k))

/-- Lemma 2.34. The forward map of the grading equivalence, expressed by restriction. -/
theorem gradingEquiv_apply (p : Parameters) (g : ↥(TCG p.d₁ p.d₂ p.a p.b))
    (e : GeomEdge (calU p.a p.b p.d₁)) :
    (gradingEquiv p g).val e = g.val (frameInclusion p e) := rfl

/-- Lemma 2.34. The inverse grading map on the embedded frame. -/
theorem gradingEquiv_symm_on_frame (p : Parameters)
    (f : {g : Grading (calU p.a p.b p.d₁) // ConnectedGrading g ∧ Surp _ g = 0})
    (e : GeomEdge (calU p.a p.b p.d₁)) :
    ((gradingEquiv p).symm f).val (frameInclusion p e) = f.val e := by
  have h := congrArg (fun x => x.val e) ((gradingEquiv p).apply_symm_apply f)
  exact h

theorem gradingEquiv_symm_off_frame (p : Parameters)
    (f : {g : Grading (calU p.a p.b p.d₁) // ConnectedGrading g ∧ Surp _ g = 0})
    (e : GeomEdge (maximalDyckPath p.d₁ p.d₂))
    (he : frameLength p ≤ ((edgeEquiv _).symm e).val) :
    ((gradingEquiv p).symm f).val e = 0 := by
  let i : Fin (ambientLength p) := Fin.cast (ambient_length p) ((edgeEquiv _).symm e)
  have htail : ∃ j : Fin p.k, i = Fin.natAdd (frameLength p) j := by
    refine ⟨⟨i.val-frameLength p, by have hi : i.val < frameLength p+p.k := i.isLt; have he' : frameLength p ≤ i.val := he; omega⟩, ?_⟩
    apply Fin.ext
    dsimp [i]
    omega
  obtain ⟨j, hj⟩ := htail
  change extendGrades p.k (frameIndex p f.val) i = 0
  rw [hj]
  simp [extendGrades]

private theorem take_shapePrefix (shape : ℕ → Bool) {n N : ℕ} (h : n ≤ N) :
    (KroneckerDyck.shapePrefix shape N).take n = KroneckerDyck.shapePrefix shape n := by
  rw [show N = n+(N-n) by omega, KroneckerDyck.shapePrefix_add]
  simp [KroneckerDyck.shapePrefix]

theorem frame_prefix (p : Parameters) :
    (calU p.a p.b p.d₁).steps =
      (maximalDyckPath p.d₁ p.d₂).steps.take (frameLength p) := by
  rw [frame_steps]
  exact (take_shapePrefix _ (by change p.a+p.b+1 ≤ p.d₁+p.d₂; have := p.length_eq; omega)).symm

/-- The inclusion preserves both endpoints of the actual geometric edge. -/
theorem frameInclusion_val (p : Parameters) (e : GeomEdge (calU p.a p.b p.d₁)) :
    (frameInclusion p e).val = e.val := by
  obtain ⟨i, rfl⟩ := (edgeEquiv (calU p.a p.b p.d₁)).surjective e
  have hi : i.val+1 ≤ frameLength p := by
    have hi := i.isLt; have hn := frame_length p; omega
  change edge (maximalDyckPath p.d₁ p.d₂) _ = edge (calU p.a p.b p.d₁) i
  simp only [Equiv.symm_apply_apply, Fin.val_cast, Fin.val_castAdd,
    edge, vertex, frame_prefix, List.take_take, Nat.min_eq_left (by omega : i.val ≤ frameLength p),
    Nat.min_eq_left hi]
  congr 2 <;> simp [maximalDyckPath, calU, runPath, ofSteps]

end KroneckerNaturalFrame

namespace KroneckerNaturalFrame
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerCompatibility
open KroneckerFrameIdentity KroneckerSourceNaturalGradings KroneckerManuscriptRun
open KroneckerSourceHorizontalShadow KroneckerSourceCompatibility

/-- The initial cyclic interval with exactly the frame's edges. -/
def initialShadow (p : Parameters) : CyclicSubpath (maximalDyckPath p.d₁ p.d₂) where
  first := ⟨0, by rw [ambient_length]; simp [ambientLength, frameLength]⟩
  last := ⟨p.a+p.b, by rw [ambient_length]; simp [ambientLength, frameLength]; omega⟩

@[simp] theorem initialShadow_length (p : Parameters) :
    cyclicLength (initialShadow p).first (initialShadow p).last = frameLength p := by
  simp [initialShadow, cyclicLength, frameLength]

theorem geometric_position (p : Parameters)
    (g : ↥(TCG p.d₁ p.d₂ p.a p.b)) :
    RootComponent (geometricTrace g.val) (frameLength p) ∧
      KroneckerDirectShadowBudget.ZeroOn (geometricTrace g.val) (frameLength p) (ambientLength p) := by
  rw [ambient_trace]
  exact KroneckerDirectCoprimePosition.natural_tight_position
    (by have := p.ha; have := p.hd₁; omega)
    (by have := p.hab; have := p.hd₂; omega)
    p.length_eq p.hd₁ p.hd₂ p.determinant _ ((ambient_tight_iff p _).mp g.property)

theorem firstH_source {P : TNEPath} (g : Grading P) (u v : Edge P)
    (hp : 0 < g (edgeEquiv P u)) :
    FirstHShadow g u v ↔ PositiveH (geometricTrace g) u.val ∧
      FirstClosure (geometricTrace g) u.val (lift P.steps.length u.val v.val) :=
  (firstH_ofBounded_iff (bounded g) u v hp).trans
    (KroneckerPaperPathGradings.firstShadow_source_first (bounded g) u v)

theorem initialShadow_first (p : Parameters) (g : ↥(TCG p.d₁ p.d₂ p.a p.b)) :
    0 < g.val (edgeEquiv _ (initialShadow p).first) ∧
      FirstHShadow g.val (initialShadow p).first (initialShadow p).last := by
  have hr := (geometric_position p g).1
  have hf := (root_iff_source_first (a := 0) (by simp [frameLength] : 0 < frameLength p)
    (E := geometricTrace g.val) (F := geometricTrace g.val) (by intro k _; simp)).mp hr
  have hp := (KroneckerPaperPathGradings.positiveH_edge (bounded g.val)
    (initialShadow p).first).mp hf.1
  refine ⟨hp.2, (firstH_source g.val _ _ hp.2).mpr ⟨hf.1, ?_⟩⟩
  simpa [initialShadow, lift, frameLength] using hf.2

theorem shadow_bounds (p : Parameters) (g : ↥(TCG p.d₁ p.d₂ p.a p.b))
    (D : CyclicSubpath (maximalDyckPath p.d₁ p.d₂))
    (hp : 0 < g.val (edgeEquiv _ D.first)) (hs : FirstHShadow g.val D.first D.last) :
    D.first.val ≤ D.last.val ∧ D.last.val < frameLength p := by
  obtain ⟨hr, hz⟩ := geometric_position p g
  have hf := (firstH_source g.val _ _ hp).mp hs
  have hu : D.first.val < frameLength p := by
    by_contra h
    have hzero := hz D.first.val (by omega) (by have := D.first.isLt; have := ambient_length p; omega)
    have hpos := (KroneckerPaperPathGradings.positiveH_edge (bounded g.val) D.first).mp hf.1
    have ht := KroneckerPaperPathGradings.geometricTrace_edge (bounded g.val) D.first
    rw [trace_bounded] at ht
    rw [ht, hpos.1] at hzero
    simpa using (show ¬ g.val (edgeEquiv _ D.first) = 0 from Nat.ne_of_gt hp) hzero
  have hmin : ∀ i, i ≤ frameLength p →
      debt (geometricTrace g.val) (frameLength p) ≤ debt (geometricTrace g.val) i := by
    intro i hi
    rw [hr.2.2.1]
    by_cases h0 : i = 0
    · subst i; rfl
    · by_cases hn : i = frameLength p
      · subst i; exact le_of_eq hr.2.2.1.symm
      · exact (hr.2.2.2 i (by omega) (by omega)).le
  obtain ⟨e, he, hc⟩ := KroneckerDirectShadowBudget.closure_before_end hu hf.1 hmin
  have heq := first_unique hf.2 hc
  have hv := D.last.isLt
  have hn := ambient_length p
  unfold lift at heq
  split_ifs at heq with h
  · exact ⟨h, by omega⟩
  · have hlen : frameLength p ≤ ambientLength p := Nat.le_add_right _ _
    omega

/-- Any nonwrapping interval inside an initial interval is literally included. -/
theorem included_initial {P : TNEPath} (D C : CyclicSubpath P)
    (hc : C.first.val = 0) (hd : D.first.val ≤ D.last.val) (he : D.last.val ≤ C.last.val) :
    D.Included C := by
  have hlen : C.edges.length = C.last.val+1 := by
    simp [CyclicSubpath.edges, cyclicLength, hc]
  refine ⟨D.first.val, D.last.val+1, by omega, by omega, ?_⟩
  apply List.ext_getElem
  · simp [CyclicSubpath.edges, cyclicLength, hd, hc]; omega
  · intro i hi hi'
    simp only [CyclicSubpath.edges, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    congr 1
    apply Fin.ext
    have hk : D.first.val+i < P.steps.length := by
      have ht := D.last.isLt
      simp [CyclicSubpath.edges, cyclicLength, hd] at hi
      omega
    simp only [cyclicIndex_val, hc, Nat.zero_add, ite_eq_left hk]

theorem maximal_shadow_iff (p : Parameters) (g : ↥(TCG p.d₁ p.d₂ p.a p.b))
    (D : CyclicSubpath (maximalDyckPath p.d₁ p.d₂)) :
    MaximalHShadowSubpath g.val D ↔ D = initialShadow p := by
  have hf := initialShadow_first p g
  have hall (C : CyclicSubpath (maximalDyckPath p.d₁ p.d₂))
      (hp : 0 < g.val (edgeEquiv _ C.first)) (hs : FirstHShadow g.val C.first C.last) :
      C.Included (initialShadow p) := by
    have hb := shadow_bounds p g C hp hs
    exact included_initial C _ rfl hb.1 (by change C.last.val ≤ p.a+p.b; dsimp [frameLength] at hb; omega)
  constructor
  · intro hd
    have hin := hd.2.2 _ hf.1 hf.2 (hall D hd.1 hd.2.1)
    obtain ⟨i,j,hij,hj,hlist⟩ := hin
    have hlength := congrArg List.length hlist
    have hb := shadow_bounds p g D hd.1 hd.2.1
    have hlenD : D.edges.length = D.last.val-D.first.val+1 := by
      simp [CyclicSubpath.edges, cyclicLength, hb.1]
    have hlenC : (initialShadow p).edges.length = frameLength p := by
      simp only [CyclicSubpath.edges, List.length_ofFn, initialShadow_length]
    rw [hlenC, List.length_take, List.length_drop, hlenD] at hlength
    have hfirst : D.first.val = 0 := by omega
    have hlast : D.last.val = p.a+p.b := by dsimp [frameLength] at *; omega
    cases D with
    | mk u v =>
      have hu : u = (initialShadow p).first := Fin.ext hfirst
      have hv : v = (initialShadow p).last := Fin.ext hlast
      cases hu; cases hv; rfl
  · rintro rfl
    exact ⟨hf.1, hf.2, fun C hp hs _ => hall C hp hs⟩

end KroneckerNaturalFrame

namespace KroneckerNaturalFrame
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerCompatibility
open KroneckerFrameIdentity KroneckerSourceNaturalGradings KroneckerManuscriptRun
open KroneckerColoring KroneckerWeights KroneckerSourceGradingDictionary
open KroneckerSourceIntervalCounts
open scoped BigOperators

/-- Both total grades of an uncolored connected frame are fixed. -/
theorem connected_totals (p : Parameters) (f : Fin (frameLength p) → ℕ)
    (hf : ConnectedZero (frameShape p) f) :
    hWeight (naturalTrace (frameShape p) f) 0 (frameLength p) = p.b ∧
      vWeight (naturalTrace (frameShape p) f) 0 (frameLength p) = p.a := by
  let c := representative (encode f)
  have hc := (connectedZero_coloring (frameShape p) c).mp hf
  have ht := node_totals (frameShape p) c (KroneckerStack.connected_node hc)
  have hh := KroneckerDyck.frame_edge_counts
    (by have := p.ha; have := p.hd₁; omega)
    (by have := p.hab; have := p.hd₂; omega) p.determinant
  have he : naturalTrace (frameShape p) f = trace (frameShape p) c :=
    naturalTrace_grades (frameShape p) c
  rw [he, hWeight_total, vWeight_total]
  refine ⟨ht.1.trans hh.2, ?_⟩
  have hb := ht.2
  rw [hh.1] at hb
  norm_num at hb
  omega

theorem prefix_counts (shape : ℕ → Bool) (n : ℕ) :
    ((KroneckerDyck.shapePrefix shape n).count true : ℤ) = HEdges shape n ∧
      ((KroneckerDyck.shapePrefix shape n).count false : ℤ) = VEdges shape n := by
  induction n with
  | zero => simp [KroneckerDyck.shapePrefix, HEdges, VEdges]
  | succ n ih =>
    rw [KroneckerDyck.shapePrefix_add shape n 1]
    simp only [List.count_append, Nat.cast_add, KroneckerDyck.hedges_succ, KroneckerDyck.vedges_succ]
    simp only [ih.1, ih.2]
    cases hs : shape n <;> simp [hs]

theorem frame_counts (p : Parameters) :
    (calU p.a p.b p.d₁).steps.count true = p.a+1 ∧
      (calU p.a p.b p.d₁).steps.count false = p.b := by
  have h := prefix_counts (frameShape p) (frameLength p)
  have hh := KroneckerDyck.frame_edge_counts
    (by have := p.ha; have := p.hd₁; omega)
    (by have := p.hab; have := p.hd₂; omega) p.determinant
  rw [frame_steps]
  constructor
  · exact_mod_cast h.1.trans hh.1
  · exact_mod_cast h.2.trans hh.2

abbrev initialReal (p : Parameters) :=
  NEReal (maximalDyckPath p.d₁ p.d₂) (initialShadow p).first (initialShadow p).last

theorem initialReal_length (p : Parameters) : (initialReal p).steps.length = frameLength p := by
  rw [cyclicRealization_length, initialShadow_length]

theorem initialReal_steps (p : Parameters) :
    (initialReal p).steps = (calU p.a p.b p.d₁).steps := by
  rw [NEReal_steps, initialShadow_length]
  simpa only [initialShadow, List.rotate_zero] using (frame_prefix p).symm

theorem initial_index (p : Parameters) (g : Grading (maximalDyckPath p.d₁ p.d₂)) :
    indexEquiv (initialReal p) (frameLength p) (initialReal_length p)
      (NERealGrading g (initialShadow p).first (initialShadow p).last) =
        restrictGrades (ambientIndex p g) := by
  funext i
  simp only [indexEquiv, Equiv.coe_fn_mk, NERealGrading, Function.comp_apply,
    cyclicAmbientEdge, Equiv.symm_apply_apply, ambientIndex, restrictGrades]
  congr 1
  congr 1
  apply Fin.ext
  have hi : i.val < (maximalDyckPath p.d₁ p.d₂).steps.length := by
    have hi := i.isLt; have hn := ambient_length p
    have hlen : frameLength p ≤ ambientLength p := Nat.le_add_right _ _
    omega
  simp only [cyclicIndex_val, initialShadow, Nat.zero_add]
  change (if i.val < (maximalDyckPath p.d₁ p.d₂).steps.length then i.val
    else i.val-(maximalDyckPath p.d₁ p.d₂).steps.length) = i.val
  simp only [ite_eq_left hi]

theorem initial_trace (p : Parameters) (g : Grading (maximalDyckPath p.d₁ p.d₂)) :
    geometricTrace (NERealGrading g (initialShadow p).first (initialShadow p).last) =
      naturalTrace (frameShape p) (restrictGrades (ambientIndex p g)) := by
  rw [← initial_index p g]
  apply geometricTrace_index
  intro i
  simp only [initialReal_steps, frame_steps, KroneckerDyck.shapePrefix, List.getElem_ofFn]

theorem initial_realization_properties (p : Parameters)
    (g : ↥(TCG p.d₁ p.d₂ p.a p.b)) :
    let f := NERealGrading g.val (initialShadow p).first (initialShadow p).last
    ConnectedGrading f ∧ Surp (initialReal p) f = 0 ∧
      TEG f = (initialReal p).steps.count false ∧
      TNG f = (initialReal p).steps.count true-1 ∧
      (initialReal p).steps.count false = p.b ∧ TNG f = p.a := by
  dsimp only
  have hc := restrictGrades_connected p _ ((ambient_tight_iff p _).mp g.property)
  have ht := connected_totals p _ hc
  have he := TEG_cast (NERealGrading g.val (initialShadow p).first (initialShadow p).last)
  have hv := TNG_cast (NERealGrading g.val (initialShadow p).first (initialShadow p).last)
  rw [initial_trace, initialReal_length] at he hv
  have hteg : TEG (NERealGrading g.val (initialShadow p).first (initialShadow p).last) = p.b := by
    exact_mod_cast he.trans ht.1
  have htng : TNG (NERealGrading g.val (initialShadow p).first (initialShadow p).last) = p.a := by
    exact_mod_cast hv.trans ht.2
  have hn := frame_counts p
  refine ⟨?_, ?_, ?_, ?_, ?_, htng⟩
  · unfold ConnectedGrading; rw [initial_trace, initialReal_length]; exact hc.1
  · simp only [Surp, bBal, initial_trace, initialReal_length, hc.2, sub_self]
  · rw [hteg, initialReal_steps, hn.2]
  · rw [htng, initialReal_steps, hn.1]; omega
  · rw [initialReal_steps, hn.2]

theorem zero_outside_initial (p : Parameters) (g : ↥(TCG p.d₁ p.d₂ p.a p.b))
    (e : GeomEdge (maximalDyckPath p.d₁ p.d₂))
    (he : e ∉ (initialShadow p).edges) : g.val e = 0 := by
  have hi : frameLength p ≤ ((edgeEquiv _).symm e).val := by
    have hmem := cyclicSubpath_mem_iff (maximalDyckPath p.d₁ p.d₂)
      (initialShadow p).first (initialShadow p).last e
    simp only [initialShadow, cyclicLength, Nat.zero_le, ite_true, Nat.sub_zero] at hmem
    have hnot := mt hmem.mpr he
    dsimp [frameLength]
    omega
  have hz := (geometric_position p g).2 ((edgeEquiv _).symm e).val hi
    (by have h := ((edgeEquiv _).symm e).isLt; have hn := ambient_length p; omega)
  have ht := KroneckerPaperPathGradings.geometricTrace_edge (bounded g.val) ((edgeEquiv _).symm e)
  rw [trace_bounded, Equiv.apply_symm_apply] at ht
  rw [ht] at hz
  split_ifs at hz <;> exact hz

/-- Lemma 2.32 (`lem:frame-shadow-decomposition`, p. 27) with the stronger one-component conclusion M = 1.
The family enumerates all maximal horizontal shadows, is pairwise disjoint,
and has every connectedness and total-grade property in the manuscript. -/
theorem maximal_shadow_decomposition (p : Parameters)
    (g : ↥(TCG p.d₁ p.d₂ p.a p.b)) :
    ∃ (M : ℕ) (C : Fin M → CyclicSubpath (maximalDyckPath p.d₁ p.d₂)),
      M = 1 ∧
      (∀ D, MaximalHShadowSubpath g.val D ↔ ∃ i, C i = D) ∧
      (∀ i j, i ≠ j → (C i).Disjoint (C j)) ∧
      (∀ e, (∀ i, e ∉ (C i).edges) → g.val e = 0) ∧
      (∀ i, let f := NERealGrading g.val (C i).first (C i).last
        let U := NEReal _ (C i).first (C i).last
        ConnectedGrading f ∧ TEG f = U.steps.count false ∧ TNG f ≤ U.steps.count true-1) ∧
      (∑ i, (NEReal _ (C i).first (C i).last).steps.count false) = p.b ∧
      (∑ i, TNG (NERealGrading g.val (C i).first (C i).last)) = p.a := by
  refine ⟨1, fun _ => initialShadow p, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D
    rw [maximal_shadow_iff]
    constructor
    · intro h; exact ⟨0, h.symm⟩
    · rintro ⟨_, h⟩; exact h.symm
  · intro i j h; exact (h (Subsingleton.elim i j)).elim
  · intro e h; exact zero_outside_initial p g e (h 0)
  · intro i
    have h := initial_realization_properties p g
    exact ⟨h.1, h.2.2.1, h.2.2.2.1.le⟩
  · simpa using (initial_realization_properties p g).2.2.2.2.1
  · simpa using (initial_realization_properties p g).2.2.2.2.2

end KroneckerNaturalFrame
#print axioms KroneckerNaturalFrame.gradingEquiv
#print axioms KroneckerNaturalFrame.maximal_shadow_decomposition

namespace KroneckerNaturalFrame
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerFrameIdentity KroneckerManuscriptRun

/-- Package the determinant-one dimensions without an arrow-count parameter. -/
def parameters (a b d₁ d₂ : ℕ) (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b)
    (h₁ : a < d₁) (h₂ : b < d₂) (hdet : (b : ℤ)*d₁-(a : ℤ)*d₂=1) : Parameters where
  m := 3
  a := a
  b := b
  d₁ := d₁
  d₂ := d₂
  k := d₁+d₂-(a+b+1)
  hm := le_rfl
  ha := ha
  hab := hab
  coprime := hc
  hd₁ := h₁
  hd₂ := h₂
  determinant := hdet
  length_eq := by omega

/-- Lemma 2.34 (`lem:frame-grading-bijection`, p. 34) with no color bound or arrow-count parameter.
Specialize d₁,d₂ to the manuscript's FrameWidth(a,b), FrameHeight(a,b). -/
def restriction_zero_extension (a b d₁ d₂ : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hc : Nat.Coprime a b) (h₁ : a < d₁) (h₂ : b < d₂)
    (hdet : (b : ℤ)*d₁-(a : ℤ)*d₂=1) :
    ↥(TCG d₁ d₂ a b) ≃
      {f : Grading (calU a b d₁) // ConnectedGrading f ∧ Surp _ f = 0} :=
  gradingEquiv (parameters a b d₁ d₂ ha hab hc h₁ h₂ hdet)

/-- Lemma 2.34. The inverse grading map away from the image of the frame. -/
theorem gradingEquiv_symm_off_range (p : Parameters)
    (f : {g : Grading (calU p.a p.b p.d₁) // ConnectedGrading g ∧ Surp _ g = 0})
    (e : GeomEdge (maximalDyckPath p.d₁ p.d₂))
    (he : e ∉ Set.range (frameInclusion p)) :
    ((gradingEquiv p).symm f).val e = 0 := by
  apply gradingEquiv_symm_off_frame p f e
  by_contra h
  let i : Fin (frameLength p) := ⟨((edgeEquiv _).symm e).val, by omega⟩
  apply he
  refine ⟨edgeEquiv _ (Fin.cast (frame_length p).symm i), ?_⟩
  apply (edgeEquiv _).symm.injective
  simp only [frameInclusion, Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

end KroneckerNaturalFrame
#print axioms KroneckerNaturalFrame.restriction_zero_extension
