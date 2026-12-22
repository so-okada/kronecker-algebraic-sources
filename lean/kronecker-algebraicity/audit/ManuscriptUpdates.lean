import KroneckerAlgebraic

/-! Correspondence checks for Sections 1–7 of `kronecker-algebraic.tex`.
The checks use the continuity proofs of nonemptiness, restriction and the
canonical frame formulas. The calculation for (n, sn − 1) follows the proof
of Lemma 6.18 in the algebraicity manuscript. These checks are separate
from the library proofs of the growth and algebraicity theorems. -/

set_option autoImplicit false

section Dimensions
open KroneckerManuscriptTarget KroneckerScopedCanonicalPublishedEuler KroneckerReadableMain

/-- Section 1, p. 1. For positive coprime dimensions `a` at source vertex `0` and `b` at target
vertex `1`, the quadratic test in ℤ characterizes nonemptiness of the stable orbit space of K(m). -/
private theorem allowed_iff (m a b : ℕ) (hm : 3 ≤ m) :
    Allowed (family geometry) m a b ↔
      0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
        (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ) * a * b ≤ 1 := by
  constructor
  · rintro ⟨ha, hb, hc, h⟩
    exact ⟨ha, hb, hc, (nonempty_domain m hm a b ha hb hc).mp h⟩
  · rintro ⟨ha, hb, hc, h⟩
    exact ⟨ha, hb, hc, (nonempty_domain m hm a b ha hb hc).mpr h⟩

-- Equation (1.4) and the choice of sequence in Lemma 6.19, Claim 4.
#check KroneckerManuscriptCorollaries.profile_joint
#check KroneckerManuscriptCorollaries.dimension_sequence

end Dimensions

-- Equations (1.7)–(1.10), p. 2. The limit runs over all positive coprime
-- pairs at the given offsets. Its filter is nontrivial for either sign of qv − pu.
#check KroneckerAlgebraic.Manuscript.offsetFilter_neBot
#check KroneckerAlgebraic.Manuscript.offset_normalization
#check KroneckerAlgebraic.Manuscript.coprime_offset

-- Check the combined theorem, including the nonvacuity and normalization proofs.
run_cmd do
  let decl := ``KroneckerAlgebraic.Manuscript.coprime_offset
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  Lean.logInfo m!"Fixed-offset theorem {decl} uses {axioms.toList}"

-- Lemma 4.7 (p. 73). The same m, W and endpoints occur on both sides.
-- At j = m the term containing G_{m+1} vanishes in (4.21).
section Recurrences
open KroneckerAlgebraic KroneckerAlgebraic.CycleSystem

example {m L : ℕ} (W : Fin L → Bool) (a b : Fin L) :
    rDebtSeries m (m + 1) W a b = 0 ∧
      nextVerticalTerm W (countingSystem (m := m) W) ⟨m, Nat.lt_succ_self m⟩ a b = 0 :=
  ⟨rDebtSeries_zero_of_debt (Nat.lt_succ_self m) W a b, by simp [nextVerticalTerm]⟩

end Recurrences

#print axioms KroneckerAlgebraic.CycleSystem.scalar_of_recurrences
#print axioms KroneckerAlgebraic.CycleSystem.recurrences_of_scalar
#print axioms KroneckerAlgebraic.CycleSystem.recurrences_unique
#print axioms KroneckerAlgebraic.CycleSystem.countingSystem_recurrences
#print axioms KroneckerAlgebraic.CycleSystem.satisfiesRecurrences_iff_binomMatDiscDiff
#print axioms KroneckerAlgebraic.CycleSystem.binomMatDiscDiff_iff_scalar
#print axioms KroneckerAlgebraic.CycleSystem.binomMatDiscDiff_unique
#print axioms KroneckerAlgebraic.CycleSystem.countingSystem_binomMatDiscDiff

section Stability
open KroneckerCanonicalKroneckerModuli KroneckerFiniteQuiverHom
open scoped BigOperators

/-- Section 1, (1.1), p. 1. For the arrows from 0 to 1 the two ranks are u and v.
Both the weight and the manuscript difference are computed in ℤ. -/
private theorem stable_iff_subrep_inequality {m a b : ℕ}
    (R : Representation (source m) (target m) (dimension a b)) :
    Stable (character a b) R ↔
      ∀ S : Subrep R, 0 < size S → size S < a + b →
        0 < (a : ℤ) * (Module.finrank ℂ (S.space 1) : ℤ) -
            (b : ℤ) * (Module.finrank ℂ (S.space 0) : ℤ) := by
  have hdim : (∑ i : Fin 2, dimension a b i) = a + b := by
    simp [Fin.sum_univ_two, dimension]
  have htotal : (∑ i : Fin 2, character a b i * (dimension a b i : ℤ)) = 0 := by
    simp [Fin.sum_univ_two, character, dimension, mul_comm]
  have hw (S : Subrep R) : weight (character a b) S =
      (b : ℤ) * (Module.finrank ℂ (S.space 0) : ℤ) -
      (a : ℤ) * (Module.finrank ℂ (S.space 1) : ℤ) := by
    simp [weight, Fin.sum_univ_two, character, sub_eq_add_neg]
  rw [Stable, and_iff_right htotal, hdim]
  simp only [hw, sub_neg, sub_pos]

end Stability

section Paths
open KroneckerPaperPaths KroneckerNaturalPathGradings
open KroneckerPaperPathGradings (Vertical Horizontal)

/-- Definition 2.1, p. 3. Among paths from the origin, the endpoint (0,1)
or (1,0) determines the entire path, respectively N or E. -/
private theorem unit_endpoint (P : TNEPath) (h₀ : P.origin = 0) (d : Bool) :
    vertex P P.steps.length = stepVector d ↔ P = ofSteps [d] 0 := by
  constructor
  · intro h
    simp only [vertex, h₀, zero_add, List.take_length] at h
    have hs := displacement_sum P.steps
    rw [h] at hs
    have hl : P.steps.length = 1 := by
      cases d <;> simp [stepVector] at hs <;> omega
    refine TNEPath.ext ?_ h₀
    change P.steps = [d]
    cases he : P.steps with
    | nil => simp [he] at hl
    | cons b t =>
      have ht : t = [] := by simpa [he] using hl
      subst t
      rw [he] at h
      cases b <;> cases d <;> simp [displacement, stepVector] at h ⊢
  · rintro rfl
    simp [vertex, ofSteps, displacement]

/-- Definition 2.2(2), p. 3. The prefix has exactly k edges, including at k = 0. -/
private theorem prefix_length (P : TNEPath) (k : ℕ) (hk : k ≤ P.steps.length) :
    (subpath P 0 k).steps.length = k := by
  rw [subpath_prefix_steps, List.length_take, Nat.min_eq_left hk]

/-- Definition 2.2(2), p. 3. The unique edge of U[k−1,k] has the same ordered
endpoints as the edge at zero-based position k−1 of the translated path. -/
private theorem one_edge_subpath (P : TNEPath) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ P.steps.length) :
    (subpath P (k - 1) k).steps.length = 1 ∧
      ∀ i : Edge (subpath P (k - 1) k),
        edge (subpath P (k - 1) k) i = edge P ⟨k - 1, by omega⟩ := by
  have hl : (subpath P (k - 1) k).steps.length = 1 := by
    simp only [subpath_steps, List.length_take, List.length_drop]
    omega
  refine ⟨hl, ?_⟩
  intro i
  have hi : i.val < 1 := lt_of_lt_of_eq i.isLt hl
  rw [subpath_edge P (k - 1) k hk' i]
  apply congrArg (edge P)
  apply Fin.ext
  change k - 1 + i.val = k - 1
  omega

/-- Definition 2.4(2)(b), p. 5. The empty path has a unique grading and,
for that grading, a unique color function. -/
private theorem empty_grading_and_color (m : ℕ) :
    (∃ g : Grading empty, ∀ f : Grading empty, f = g) ∧
    (∀ g : Grading empty, ∃ c : ColorFiber m g, ∀ d : ColorFiber m g, d = c) := by
  let _ : IsEmpty (GeomEdge empty) := ⟨fun e => Fin.elim0 ((edgeEquiv empty).symm e)⟩
  exact ⟨⟨fun e => isEmptyElim e, fun _ => funext fun e => isEmptyElim e⟩,
    fun _ => ⟨fun e => isEmptyElim e, fun _ => funext fun e => isEmptyElim e⟩⟩

-- Algebraicity Definitions 2.4(4)–(5) and 2.6 (pp. 5–6) use the heights and
-- candidate boundaries of continuity Definitions 2.6 and 2.8. Continuity
-- Lemma 2.9, Claims 3 and 4, characterizes the greedy index and full map.
-- In Definition 2.6(1), a vertical edge v has manuscript index r = edgeIndex v.val + 1.
-- The test includes every prefix through r.
#check KroneckerPredecessor.validThrough_iff_height
#check KroneckerPredecessor.height_index_exists_iff
#check KroneckerNaturalPathGradings.hPrecEIdx_eq_some_iff_valid
#check KroneckerNaturalPathGradings.hPrec_apply
#check KroneckerNaturalPathGradings.isHPrecursor_iff_eq_hPrec

/-- Definition 2.6(2), p. 6. With no north edges the h-precursor exists and
is unique, even if the path contains east edges. -/
private theorem empty_hPrec {P : TNEPath} (g : Grading P) [IsEmpty (Vertical P)] :
    ∃! p : Vertical P → Horizontal P, IsHPrecursor g p := by
  have h : ∀ v : Vertical P, hPrecEIdx g v ≠ none := fun v => isEmptyElim v
  refine ⟨hPrec g h, (isHPrecursor_iff_eq_hPrec g _).mpr ⟨h, rfl⟩, ?_⟩
  intro q _
  exact funext fun v => isEmptyElim v

end Paths

-- Lemma 2.12. The last assigned vertical occurrence determines the node end.
#print axioms KroneckerAlgebraic.PrecursorDetails.nodeEnd_greatest

section NodeBalance
open KroneckerPredecessor

/-- Definitions 2.11 and 2.16(1)(b), pp. 9–10. In (2.17) the roots are exactly
the saturated horizontal edges of positive grade. Each comparison uses the
balance immediately after the edge, at its one-based manuscript index. -/
private theorem node_balance_iff {n : ℕ} {U : Word n} {p : Fin n → Fin n}
    (hp : ValidThrough U p n) :
    OwnedBalance U p ↔
      ∀ x : Fin n, IsHorizontal U x → load U p n x = (U x).grade → 0 < (U x).grade →
        ∀ w : Vertical U, p w.val = x →
          balance U (w.val.val + 1) ≥ balance U (x.val + 1) := by
  constructor
  · intro hb x hx hs hg w hw
    exact hb x _ (nodeEnding_spec U p x hx hs hg) w.val w.property hw
  · intro hb x v hn w hw he
    exact hb x hn.start_horizontal hn.saturated (hn.grade_pos hp) ⟨w, hw⟩ he

end NodeBalance

-- Lemma 2.17, Claim 1 (p. 10). By continuity Lemma 2.9, Claim 1(d),
-- an edge of grade zero cannot be the precursor of a vertical edge.
#check KroneckerNaturalPathGradings.hPrecEIdx_horizontal

-- Definitions 2.19 and 2.20(2)–(4), (2.25)–(2.27), pp. 12–13.
-- A nonzero entry in row i and column j records the arrow with tail i,
-- head j = cycleNext i and label W i, the direction of edge i.val + 1.
section Cycle
open KroneckerAlgebraic

private theorem cycle_entry_iff {L : ℕ} (W : Fin L → Bool) (i j : Fin L) (label : Bool) :
    cycleMatrix W label i j = 1 ↔ j = cycleNext i ∧ W i = label := by
  change (if W i = label ∧ j.val = (i.val + 1) % L then (1 : ℚ) else 0) = 1 ↔ _
  constructor
  · intro h
    split at h
    · rename_i hlabel
      exact ⟨Fin.ext hlabel.2, hlabel.1⟩
    · exact (zero_ne_one h).elim
  · rintro ⟨rfl, h⟩
    exact ite_eq_left ⟨h, rfl⟩

/-- Definition 2.20(4), p. 13. The rational matrix entry is the image of
the integer entry in (2.27), including when the head or the label differs. -/
private theorem cycle_entry_cast {L : ℕ} (W : Fin L → Bool) (i j : Fin L) (label : Bool) :
    cycleMatrix W label i j =
      ((if j = cycleNext i ∧ W i = label then 1 else 0 : ℤ) : ℚ) := by
  by_cases h : j = cycleNext i ∧ W i = label
  · rw [ite_eq_left h, Int.cast_one]
    exact (cycle_entry_iff W i j label).mpr h
  · rw [ite_eq_right h, Int.cast_zero]
    change (if W i = label ∧ j.val = (i.val + 1) % L then (1 : ℚ) else 0) = 0
    exact ite_eq_right fun h' => h ⟨Fin.ext h'.2, h'.1⟩

end Cycle

-- Check the dependencies of the local proofs separately from the library profiles.
run_cmd do
  for decl in [``stable_iff_subrep_inequality, ``unit_endpoint, ``prefix_length, ``one_edge_subpath,
      ``empty_grading_and_color, ``empty_hPrec, ``node_balance_iff, ``cycle_entry_iff, ``cycle_entry_cast] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    Lean.logInfo m!"Manuscript check {decl} uses {axioms.toList}"

-- Lemmas 3.3, 3.4 and 3.7. The restricted word has the translated precursor indices.
#check KroneckerPredecessor.IsNode.internal_assignment
#check KroneckerNaturalPathGradings.node_inside
#check KroneckerNaturalPathGradings.closed_subpath
#print axioms KroneckerAlgebraic.PrecursorDetails.node_restriction_precursors

-- Definition 3.9 and Lemma 3.10 (pp. 36–37). A cut at i inspects U_{i+1}
-- only when i < n. At n = 1 the initial cut is the final cut.
#check KroneckerAlgebraic.NodeCuts.nextCut
#print axioms KroneckerAlgebraic.NodeCuts.nodeCutSeqs_singleton
#print axioms KroneckerAlgebraic.NodeCuts.nodeCutSeqs_nonempty
#print axioms KroneckerAlgebraic.NodeCuts.nodeCutSeqs_ncard

section Restrictions
open KroneckerPredecessor

-- Lemma 3.17, Claims 1–3 (p. 44). The last occurrence v gives q = v.val + 1.
-- In (3.26) only vertical edges have a precursor. In (3.27) both boundaries
-- 0 and q are included. The same restriction preserves every prefix load.
example {n : ℕ} {U : Word n} {p : Fin n → Fin n} (hp : ValidThrough U p n) (v : Fin n) :
    let x : Fin n := ⟨0, Nat.zero_lt_of_lt v.isLt⟩
    let V := restrictionWord U x v
    let ι := restrictionEmbed x v
    ∃ f : Fin (restrictionLength x v) → Fin (restrictionLength x v),
      ValidThrough V f (restrictionLength x v) ∧
      (∀ i, ¬ IsHorizontal U (ι i) → ι (f i) = p (ι i)) ∧
      (∀ k ≤ restrictionLength x v, balance V k = balance U k) ∧
      (∀ k ≤ restrictionLength x v, ∀ i, load V f k i = load U p k (ι i)) := by
  intro x V ι
  have hc : ClosedInterval U p x v := fun _ _ _ => Nat.zero_le _
  have hx : x.val = 0 := rfl
  refine ⟨closedMap hc hp, closed_valid hc hp, closedMap_embed hc hp, ?_, ?_⟩
  · intro k hk
    exact (restriction_balance U x v hk).trans (by rw [hx, zero_add, balance_zero, sub_zero])
  · intro k hk i
    exact (closed_load hc hp hk i).trans (by rw [hx, zero_add])

-- Definition 2.39 (pp. 23–24) and Lemma 3.19, (3.30)–(3.31) on p. 46.
-- Taking and dropping the first q letters preserve the colors as well as the grades.
example {m : ℕ} (U B : List (KroneckerStack.ColoredEdge m)) :
    (U ++ B).take U.length = U ∧ (U ++ B).drop U.length = B :=
  ⟨List.take_left, List.drop_left⟩

end Restrictions

-- Lemma 3.23, Claims 3--4, in occurrence indices.
#print axioms KroneckerAlgebraic.PrecursorDetails.vertical_precursor_greatest
#print axioms KroneckerAlgebraic.PrecursorDetails.vertical_debt_step
#print axioms KroneckerAlgebraic.PrecursorDetails.vertical_debt_step_int

-- Lemma 3.21, Claims 2(a)–(c) (pp. 48–50). The two input maps suffice for
-- existence. The offset q in (3.36) applies to the second factor.
#check KroneckerAlgebraic.PrecursorDetails.concatenation_precursors
#check KroneckerShellTraceClaims.copied_precursor
#check KroneckerPaperPathGradings.hPrecursor_exists_iff
-- Lemma 2.8, Claim 3(a), and Lemma 3.23, Claims 1--2.
#print axioms KroneckerAlgebraic.PrecursorDetails.extend_of_positive_debt

-- Lemmas 3.25–3.27 (pp. 51–55). The child occupies the suffix after
-- the first h₁ edges. The last vertical edge has grade k and uses one
-- unit of debt. The fiber equivalence fixes length and both endpoints.
#check KroneckerAlgebraic.partial_root
#check KroneckerAlgebraic.partial_horizontal
#check KroneckerAlgebraic.partial_child
#check KroneckerAlgebraic.partial_vertical
#check KroneckerAlgebraic.partialFiberEquiv

-- Lemma 4.3, Claim 2(b) (pp. 69–70), at d ≤ k, and Lemma 4.4 (pp. 71–72).
-- The hypothesis in (4.11) is empty for s = 0. Both sides of (4.12) then vanish.
#check KroneckerAlgebraic.deltaIter
#check KroneckerAlgebraic.CatalyticExpr.coeff_eval_congr
#check KroneckerAlgebraic.CatalyticExpr.coeff_edge_eval_congr

section IntegerFrames
open KroneckerManuscriptTarget KroneckerScopedCanonicalPublishedEuler KroneckerReadableMain
open KroneckerManuscriptCanonicalFrame KroneckerMechanicalWords KroneckerMechanicalRuns

set_option maxHeartbeats 800000

/-- Lemma 6.18, Claim 2 (pp. 102–103). The pairs (n, sn − 1) belong to 𝒜ₘ.
Their canonical width and slope use continuity Definition 2.29. -/
private theorem integer_frame_data (m s n : ℕ) (hs : 2 ≤ s) (hsm : 2 * s ≤ m) (hn : 2 ≤ n) :
    Allowed (family geometry) m n (s * n - 1) ∧
      FrameWidth n (s * n - 1) = 2 * n - 1 ∧
      FrameSlope n (s * n - 1) = (s : ℝ) - 2 / (2 * (n : ℝ) - 1) := by
  have hm : 3 ≤ m := by omega
  have hsn : 2 * n ≤ s * n := Nat.mul_le_mul_right n hs
  have hlt : n < s * n - 1 := by omega
  have hc : Nat.Coprime n (s * n - 1) := by
    change Nat.gcd n (s * n - 1) = 1
    apply Nat.eq_one_of_dvd_one
    have h := Nat.dvd_sub
      (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left n (s * n - 1)) s)
      (Nat.gcd_dvd_right n (s * n - 1))
    rwa [show s * n - (s * n - 1) = 1 by omega] at h
  have hw : FrameWidth n (s * n - 1) = 2 * n - 1 := by
    have ht : n - 1 = inverseResidue n (s * n - 1) := by
      refine inverseResidue_unique hn hc (by omega) (by omega) ?_
      refine ⟨(s : ℤ) * n - s - 1, ?_⟩
      rw [Nat.cast_sub (show 1 ≤ s * n by omega), Nat.cast_sub (show 1 ≤ n by omega)]
      push_cast
      ring
    rw [frameWidth_formula, ← ht]
    omega
  refine ⟨(allowed_iff m n (s * n - 1) hm).mpr ⟨by omega, by omega, hc, ?_⟩, hw, ?_⟩
  · have hb : 2 * (s * n - 1) ≤ m * n := by
      have h := Nat.mul_le_mul_right n hsm
      rw [Nat.mul_assoc] at h
      omega
    obtain ⟨hq, hneg⟩ := KroneckerManuscriptInteriorDetails.principal_quadratic
      m n (s * n - 1) hm (by omega) hlt.le hb
    exact (hq.trans_lt hneg).le.trans zero_le_one
  · rw [frameSlope_formula hn hlt hc, hw, Nat.cast_sub (show 1 ≤ s * n by omega),
      Nat.cast_sub (show 1 ≤ 2 * n by omega)]
    push_cast
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    -- Multiply the slope identity by n(2n − 1), the product of the two denominators.
    have hdiv (x y z : ℝ) (hy : y ≠ 0) : x / y * (y * z) = x * z := by
      rw [← mul_assoc, div_mul_cancel₀ _ hy]
    have hden := mul_ne_zero hn0 hd
    apply mul_right_cancel₀ hden
    rw [sub_mul, sub_mul (s : ℝ), hdiv _ _ _ hn0, div_mul_cancel₀ _ hden,
      mul_comm (n : ℝ) (2 * (n : ℝ) - 1), hdiv _ _ _ hd]
    ring

/-- The floor at a boundary i of the first n runs in Lemma 6.18, Claim 2.
The two nonzero corrections occur on 1 ≤ i < n and i = n. -/
private theorem integer_frame_prefix (s n i : ℕ) (hn : 2 ≤ n) (hi : i ≤ n) :
    mechanicalPrefix ((s : ℝ) - 2 / (2 * (n : ℝ) - 1)) 0 i =
      (i : ℤ) * s - (if i = 0 then 0 else if i = n then 2 else 1) := by
  by_cases hi0 : i = 0
  · subst i
    simp [mechanicalPrefix]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  rw [mechanicalPrefix, zero_add, mul_sub, ← mul_div_assoc, ite_eq_right hi0]
  by_cases h : i = n
  · subst i
    rw [ite_eq_left rfl]
    apply Int.floor_eq_iff.mpr
    push_cast
    have hl : 1 < (n : ℝ) * 2 / (2 * (n : ℝ) - 1) :=
      (lt_div_iff₀ hd).mpr (by linarith)
    have hu : (n : ℝ) * 2 / (2 * (n : ℝ) - 1) < 2 :=
      (div_lt_iff₀ hd).mpr (by linarith)
    constructor <;> linarith
  · rw [ite_eq_right h]
    apply Int.floor_eq_iff.mpr
    push_cast
    have hiR : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
    have hiP : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hl : 0 < (i : ℝ) * 2 / (2 * (n : ℝ) - 1) := div_pos (by positivity) hd
    have hu : (i : ℝ) * 2 / (2 * (n : ℝ) - 1) < 1 :=
      (div_lt_iff₀ hd).mpr (by linarith)
    constructor <;> linarith

-- Continuity Definition 2.31 appends the final run of length one.
-- Positions 0 and n − 1 have length s − 1. When n = 2 there is no middle run.
example (m s n : ℕ) (hs : 2 ≤ s) (hsm : 2 * s ≤ m) (hn : 2 ≤ n) :
    FrameRun n (s * n - 1) = KroneckerPaperPaths.runPath
      (List.ofFn (fun i : Fin n => if i.val = 0 ∨ i.val + 1 = n then s - 1 else s) ++ [1]) 0 := by
  obtain ⟨hA, _, hσ⟩ := integer_frame_data m s n hs hsm hn
  have hlt : n < s * n - 1 := by
    have h := Nat.mul_le_mul_right n hs
    omega
  rw [frameRun_formula hn hlt hA.2.2.1, hσ]
  have hrun (i : Fin n) :
      natRun ((s : ℝ) - 2 / (2 * (n : ℝ) - 1)) 0 (0 + i.val) =
        if i.val = 0 ∨ i.val + 1 = n then s - 1 else s := by
    have hi := i.isLt
    rw [zero_add, natRun, mechanicalRun, integer_frame_prefix s n (i.val + 1) hn hi,
      integer_frame_prefix s n i.val hn hi.le]
    rw [show ((i.val + 1 : ℕ) : ℤ) * s = (i.val : ℤ) * s + s by
      push_cast
      ring]
    simp only [show i.val + 1 ≠ 0 by omega, Nat.ne_of_lt hi, ite_false]
    split_ifs <;> omega
  rw [mechanicalWord, funext hrun]

end IntegerFrames

-- Lemmas 6.2, 6.19, 6.20 and 6.14.
-- Each declaration below must use only Lean's standard axioms.
#print axioms KroneckerAlgebraic.rationalRunLen_floor_or_ceil
#print axioms KroneckerAlgebraic.rationalRunLen_fundamental_bounds
#print axioms KroneckerAlgebraic.periodic_count_ge_one_fundamental
#print axioms KroneckerAlgebraic.principal_formulas

-- Lemma 2.8, Claim 3(b) on valid prefixes, node cuts, run lengths and the constant coefficient.
#print axioms KroneckerAlgebraic.PrecursorDetails.hPrecEIdxSet_greatest
#print axioms KroneckerAlgebraic.NodeCuts.cut_lengths_and_entries
#print axioms KroneckerAlgebraic.NodeCuts.prefix_length_pos
#print axioms KroneckerAlgebraic.NodeCuts.last_block_length_pos
#print axioms KroneckerAlgebraic.ratRunPairs_length
#print axioms KroneckerAlgebraic.rationalEdgeSeries_coeff_zero

-- Definition 6.7 (p. 97) and continuity Definition 10.1(1) (p. 199).
-- The source note after Definition 6.7 cites Córdova–Shao (2.26).
-- In (6.4), the endpoint ratio is the argument of that formula's logarithm.
-- Lemma 6.8 gives positivity on the open interval.
#check KroneckerRealReflectionDynamics.step
#check KroneckerRootCrossRatio.ratio
#check KroneckerRootCrossRatio.positive

-- The second identity in Weist, Theorem 6.6, gives the adjacent limit.
-- Continuity Corollary 10.14 (p. 214) identifies it with the value
-- exponentiated in the proof of Theorem 1.1, equation (6.17) on p. 108.
#check KroneckerScopedPublishedAdjacent.adjacent_limit
#check KroneckerManuscriptCorollaries.profile_central_value
#check KroneckerAlgebraic.exp_profile_one

-- Geometric inputs proved in continuity.
#print axioms KroneckerCitedGeometry.king_dimca_realization
#print axioms KroneckerSchofieldNonemptiness.schofield_imaginary_stable

-- Continuity proves these four results.
#print axioms KroneckerFiniteEnumerationSourceSplit.blmmr_theorem_4_10
#print axioms KroneckerFiniteEnumerationSourceSplit.reineke_weist_theorem_12_1
#print axioms KroneckerPublishedInputBoundary.king_walter_positive
#print axioms KroneckerPublishedInputBoundary.weist_localization

-- Continuity Proposition 2.35, Claim 2 (p. 36). Both incoming polynomials
-- have the same coefficients. The two partition weights give the tight
-- grading count, which is the coefficient of t in the counting series.
#check KroneckerPublishedEnumerationApplication.incoming_coefficient
#check KroneckerPublishedEnumerationApplication.incoming_constant
#check KroneckerPublishedEnumerationApplication.incoming_degree_cutoff
#check KroneckerManuscriptFrameDetails.incoming_specialization
#check KroneckerPublishedEnumerationApplication.incoming_partition_enumeration
#check KroneckerManuscriptFrameDetails.weighted_wall_coefficient

-- The flag calculation supplies the primitive Euler identity for that coefficient.
#print axioms BLMMRPrimitive.canonical_primitive
#print axioms BLMMRPrimitive.primitive_coefficient
#print axioms KroneckerFiniteCoefficientIntegration.finite_enumeration

-- Supplementary statements in Sections 3–5 and 7. Each entry is checked
-- directly, including the identities for all indices and all powers.
open KroneckerAlgebraic.Supplement in
run_cmd do
  let targets := [``prefix_membership, ``concatenation_prefix, ``concatenation_debts,
    ``single_classification, ``single_path_iff, ``single_count, ``single_empty,
    ``single_matrix_zero, ``single_matrix_positive, ``single_series,
    ``double_block_recovery, ``double_count, ``double_vanish, ``double_series,
    ``radius_absolute, ``lemma_7_3]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    Lean.logInfo m!"Supplementary theorem {decl} uses {axioms.toList}"

section CutBlocks
open KroneckerAlgebraic.NodeCuts KroneckerAlgebraic.Examples KroneckerPredecessor

/-- Example 3.16 (pp. 42–44). These are the actual cuts of the given word
and precursor, with the child on manuscript edges 3 and 4. -/
private theorem example_node_cuts :
    ∃ hs : Saturated nodeWord nodePrecursor,
      nodeCutSeqs nodeWord nodePrecursor hs = {([1, 2, 4, 5] : List ℕ)} ∧
      RootChild nodeWord nodePrecursor 2 3 := by
  have hroot : ∀ x : Fin 5, 1 ≤ x.val → IsHorizontal nodeWord x →
      0 < (nodeWord x).grade → x = 2 := by decide
  have howner : ∀ w : Fin 5, (¬ IsHorizontal nodeWord w ∧ nodePrecursor w = 2) ↔
      w = 3 := by decide
  have hset : assignedEdges nodeWord nodePrecursor 2 = {3} := by
    ext w
    rw [mem_assignedEdges, Finset.mem_singleton]
    exact howner w
  have hs : Saturated nodeWord nodePrecursor := by
    intro x hx hh hg
    have he := hroot x hx hh hg
    subst x
    change load nodeWord nodePrecursor 5 2 = 1
    rw [load_eq_card_assigned, hset, Finset.card_singleton]
  have hn : IsNode nodeWord nodePrecursor 2 3 := by
    refine ⟨by decide, by decide, by decide, hs 2 (by decide) (by decide) (by decide), ?_⟩
    intro w hv hw
    have he := (howner w).mp ⟨hv, hw⟩
    subst w
    exact le_rfl
  have hb : BlockSteps nodeWord nodePrecursor 1 [1, 2, 4, 5] := by
    refine BlockSteps.cons (x := (1 : Fin 5)) (t := 2) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)) ?_
    refine BlockSteps.cons (x := (2 : Fin 5)) (t := 4) (by decide) (by decide) (by decide)
      (Or.inr (Or.inr ⟨3, hn, by decide⟩)) ?_
    exact BlockSteps.cons (x := (4 : Fin 5)) (t := 5) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)) .last
  obtain ⟨xs, _, he⟩ := nodeCutSeqs_singleton (by decide : 1 ≤ 5) node_precursors hs
  have hx : [1, 2, 4, 5] ∈ nodeCutSeqs nodeWord nodePrecursor hs :=
    hb.follows node_precursors hs
  rw [he, Set.mem_singleton_iff] at hx
  subst xs
  refine ⟨hs, he, by decide, hn, ?_⟩
  intro z w hz hw _
  have hez := hroot z hz hw.start_horizontal (hw.grade_pos node_precursors)
  subst z
  exact ⟨rfl, hw.end_unique hn⟩

-- Lemmas 3.13 and 3.14 on arbitrary cut sequences and on colored walks.
run_cmd do
  let targets := [``cut_debts, ``cut_blocks, ``KroneckerAlgebraic.RootDebt.cut_blocks_of_word,
    ``example_node_cuts]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    Lean.logInfo m!"Node cut theorem {decl} uses {axioms.toList}"

end CutBlocks
