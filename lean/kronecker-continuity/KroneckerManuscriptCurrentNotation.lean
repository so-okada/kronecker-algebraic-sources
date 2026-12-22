import KroneckerManuscriptEntropyLoss
import KroneckerCurrentMechanicalNotation
import KroneckerManuscriptFlowFamily
import KroneckerManuscriptFixedCoverCount
import KroneckerRepairGeometry

/-!
# The manuscript names and their implementation indices

The chain model uses n=k-2. A connector t represents manuscript index t.val+1. Mechanical and
rational run lengths and repair ordinals use one-based manuscript indices. The equivalence lemmas state the
hypotheses under which the internal models agree with the PDF definitions.

PDF references:
- Definition 4.9 (`def:fiber-bound`, p. 66)
- Definition 5.3 (`def:mechanical-paths`, p. 74)
- Definition 7.56 (`def:chain-flow-family`, p. 138)
- Definition 7.64 (`def:marked-chain-data`, p. 144)
- Definition 9.5 (`def:shell-adjacent-exchange`, p. 175)
-/
noncomputable section
set_option autoImplicit false

namespace KroneckerManuscriptCurrentNotation
open KroneckerPaperPaths KroneckerNaturalPathGradings
open KroneckerManuscriptExchangeDefinitions
open KroneckerExchangeRepairCorrespondence

/-! ## Fiber counts and logarithmic loss in Definitions 4.9 and 4.11 and Lemma 4.12 -/
/-- Definition 4.9. Fiber bounds. -/
abbrev FibBound (m ν D : ℕ) : ℕ := KroneckerFiberBudget.fiberBudget m ν D

theorem FibBound_formula (m ν D : ℕ) :
    FibBound m ν D = (ν+D).choose D * 2^(2*m*D) := rfl

theorem FibBound_zero (m ν : ℕ) : FibBound m ν 0 = 1 :=
  KroneckerFiberBudget.fiberBudget_zero m ν

/-- Definition 4.11. The logarithmic loss function used in Lemma 4.12. -/
abbrev Loss (m : ℕ) (x : ℝ) : ℝ := KroneckerManuscriptEntropyLoss.psi m x

theorem logarithmic_fiber_bound (m ν D : ℕ) (B x : ℝ)
    (hB : 0 < B) (hx : 0 ≤ x) (hν : (ν : ℝ) ≤ B) (hD : (D : ℝ) ≤ x*B) :
    Real.log (FibBound m ν D : ℝ) ≤ B * Loss m x :=
  KroneckerManuscriptEntropyLoss.entropy_loss m ν D B x hB hx hν hD

/-- Mechanical run length with a one-based index. Definition 5.3 assumes
1 ≤ s, 0 ≤ u < 1, and 1 ≤ i; the internal natural-valued formula is total. -/
def MechRunLen (s u : ℝ) (i : ℕ) : ℕ :=
  KroneckerMechanicalWords.natRun s u (i-1)

/-- The floor difference in Definition 5.3, with the natural length cast to ℤ. -/
theorem MechRunLen_formula (s u : ℝ) (i : ℕ) (hs : 1 ≤ s) (hi : 1 ≤ i) :
    (MechRunLen s u i : ℤ) =
      ⌊u + (i : ℝ)*s⌋ - ⌊u + ((i-1 : ℕ) : ℝ)*s⌋ := by
  rw [MechRunLen, KroneckerMechanicalWords.natRun_cast s u (i-1) (by linarith)]
  simp only [KroneckerMechanicalRuns.mechanicalRun,
    KroneckerMechanicalRuns.mechanicalPrefix, Nat.sub_add_cancel hi]

/-- Definition 5.3 (`def:mechanical-paths`, p. 74).
Part (2). The one-based run length at slope p/q and intercept zero, for positive q. -/
def RatRunLen (p q i : ℕ) : ℕ :=
  MechRunLen ((p : ℝ)/q) 0 i

theorem RatRunLen_eq_MechRunLen (p q i : ℕ) :
    RatRunLen p q i = MechRunLen ((p : ℝ)/q) 0 i := rfl

theorem RatRunLen_succ (p q i : ℕ) :
    RatRunLen p q (i+1) = KroneckerMechanicalWords.natRun ((p : ℝ)/q) 0 i := by
  simp only [RatRunLen, MechRunLen, Nat.add_sub_cancel]

theorem RatRunLen_five_three :
    (RatRunLen 5 3 1, RatRunLen 5 3 2, RatRunLen 5 3 3) = (1,2,2) := by
  norm_num [RatRunLen, MechRunLen, KroneckerMechanicalWords.natRun,
    KroneckerMechanicalRuns.mechanicalRun, KroneckerMechanicalRuns.mechanicalPrefix]

/-- Definition 7.56. ChainFlow(a,k), in the incidence model with n=k-2 (k≥2 in the PDF). -/
abbrev ChainFlow (a k : ℕ) := KroneckerManuscriptFlowFamily.Family a (k-2)

open KroneckerChainIncidence KroneckerIncidenceDivergence

/-- Definition 7.56(1). The left flow at connector index t.val+1. -/
def LeftFlow (k : ℕ) (f : Edge (@incidence (k-2)) → ℝ)
    (t : Connector (k-2)) : ℝ := f ⟨(t,portBlock t 0),port_incident t 0⟩
/-- Definition 7.56(1). The middle flow at connector index t.val+1. -/
def MidFlow (k : ℕ) (f : Edge (@incidence (k-2)) → ℝ)
    (t : Connector (k-2)) : ℝ := f ⟨(t,portBlock t 1),port_incident t 1⟩
/-- Definition 7.56(1). The right flow at connector index t.val+1. -/
def RightFlow (k : ℕ) (f : Edge (@incidence (k-2)) → ℝ)
    (t : Connector (k-2)) : ℝ := f ⟨(t,portBlock t 2),port_incident t 2⟩

theorem flow_coordinates (k : ℕ) (x : ℝ)
    (C : KroneckerManuscriptFlowFamily.Coordinates (k-2) x)
    (t : Connector (k-2)) :
    LeftFlow k (KroneckerManuscriptFlowFamily.toFlow C) t = C.l t ∧
    MidFlow k (KroneckerManuscriptFlowFamily.toFlow C) t = x+1-C.l t-C.r t ∧
    RightFlow k (KroneckerManuscriptFlowFamily.toFlow C) t = C.r t :=
  KroneckerManuscriptFlowFamily.port_values C t

/-- Exact membership criterion from the PDF. Connector t represents the
one-based manuscript index t.val+1. The equivalence also holds when a=0. -/
theorem ChainFlow_mem_iff (a k : ℕ) (hk : 2 ≤ k)
    (f : Edge (@incidence (k-2)) → ℝ) :
    f ∈ ChainFlow a k ↔ ∀ t : Connector (k-2),
      (LeftFlow k f t ∈ Set.Ico ((a : ℝ)/k/256) (2*((a : ℝ)/k)/256) ∧
        KroneckerChainFlowIntegrality.OnLattice (((t.val : ℝ)+1)*((a : ℝ)/k))
          (LeftFlow k f t)) ∧
      (RightFlow k f t ∈ Set.Ioo 0 ((a : ℝ)/k/256) ∧
        KroneckerChainFlowIntegrality.OnLattice (-(((t.val : ℝ)+1)*((a : ℝ)/k)))
          (RightFlow k f t)) ∧
      MidFlow k f t = (a : ℝ)/k+1-LeftFlow k f t-RightFlow k f t := by
  -- Convert the implementation parameter n=k-2 to the manuscript parameter k.
  have hkR : ((k-2 : ℕ) : ℝ)+2 = k := by exact_mod_cast Nat.sub_add_cancel hk
  change (∃ C : KroneckerManuscriptFlowFamily.Coordinates (k-2)
    ((a : ℝ)/(((k-2 : ℕ) : ℝ)+2)), KroneckerManuscriptFlowFamily.toFlow C = f) ↔ _
  rw [hkR]
  constructor
  -- Extract the three flow coordinates from an admissible coordinate tuple.
  · rintro ⟨C,rfl⟩ t
    obtain ⟨hl,hm,hr⟩ := flow_coordinates k ((a : ℝ)/k) C t
    rw [hl,hm,hr]
    exact ⟨⟨C.left_mem t,C.left_lattice t⟩,⟨C.right_mem t,C.right_lattice t⟩,rfl⟩
  -- Reconstruct the tuple from the left and right flow values.
  · intro h
    let C : KroneckerManuscriptFlowFamily.Coordinates (k-2) ((a : ℝ)/k) :=
      { l := LeftFlow k f, r := RightFlow k f,
        left_mem := fun t => (h t).1.1, right_mem := fun t => (h t).2.1.1,
        left_lattice := fun t => (h t).1.2, right_lattice := fun t => (h t).2.1.2 }
    refine ⟨C,?_⟩
    -- Check equality on each of the three edges at every connector.
    funext e
    rcases e with ⟨⟨t,b⟩,hb⟩
    obtain ⟨p,rfl⟩ := (incident_iff_port t b).mp hb
    obtain ⟨hl,hm,hr⟩ := flow_coordinates k ((a : ℝ)/k) C t
    fin_cases p
    · exact hl
    · exact hm.trans (h t).2.2.symm
    · exact hr

/-- Definition 7.64(1). MarkedChain(a,k) with n = k−2. For k ≥ 2 the size hypothesis identifies kx
with a. -/
abbrev MarkedChain (a k : ℕ) {x : ℝ} (hx : 100000 ≤ x)
    (ha : (((k-2 : ℕ) : ℝ)+2)*x=a) := KroneckerManuscriptFixedCoverCount.Marked hx ha

/-- Definition 9.5 (`def:shell-adjacent-exchange`, p. 175).
Part (7). The total implementation agrees with the repair index on connected inputs of grade at
most three by `RepairIdx_eq_pdf`. -/
abbrev RepairIdx (ξ : AdjShellExch) (f : Grading ξ.X) : ℕ :=
  KroneckerRepairGeometry.J ξ f

section
open KroneckerMarkedDebtIndex KroneckerExchangeIntermediateLemma
open KroneckerExplicitShellCorrespondence KroneckerRepairGeometry

private theorem sameDebt_ofFn {n : ℕ} (x y : Fin n → KroneckerStack.Edge)
    (h : ∀ i, SameDebt (x i) (y i)) :
    List.Forall₂ SameDebt (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp only [List.ofFn_zero]; exact .nil
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ))

private theorem repair_ordinal (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3) :
    RepairIdx ξ f = changeIndex ξ.right ξ.r (gradedWord ξ.Y (sourceGrading ξ f)) + 1 := by
  obtain ⟨a, ha⟩ := colored_input ξ f hf hb
  rw [← ha]
  exact (geometric_position_ordinal ξ a).2

/-- Claim 3 of Lemma 9.6 (`lem:exchange-repair-index`, p. 176).
For connected gradings bounded by three, agreement on the horizontal
edges of the source shell gives equal one-based repair indices. -/
theorem RepairIdx_eq_of_horizontal (ξ : AdjShellExch) (f g : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3)
    (hg : ConnectedGrading g) (hc : ∀ e, g e ≤ 3)
    (hh : ∀ e : KroneckerPaperPathGradings.Horizontal ξ.Y,
      sourceGrading ξ f e.val = sourceGrading ξ g e.val) :
    RepairIdx ξ f = RepairIdx ξ g := by
  rw [repair_ordinal ξ f hf hb, repair_ordinal ξ g hg hc]
  have hword : List.Forall₂ SameDebt (gradedWord ξ.Y (sourceGrading ξ f))
      (gradedWord ξ.Y (sourceGrading ξ g)) := by
    unfold gradedWord
    apply sameDebt_ofFn
    intro i
    by_cases hi : ξ.Y.steps[i.val] = true
    · have he : sourceGrading ξ f (edgeEquiv ξ.Y i) =
          sourceGrading ξ g (edgeEquiv ξ.Y i) :=
        hh ⟨edgeEquiv ξ.Y i, by rw [Equiv.symm_apply_apply]; exact hi⟩
      simp only [ite_eq_left hi, he]
      exact .horizontal _
    · simp only [ite_eq_right hi]
      exact .vertical _ _
  exact congrArg (fun n : ℕ => n+1) (changeIndex_sameDebt hword ξ.right ξ.r)

end

/-- Definition 9.5 (`def:shell-adjacent-exchange`, p. 175).
Part (8). The decrease at the repair index can be zero. -/
abbrev GradeDrop (ξ : AdjShellExch) (f : Grading ξ.X) : ℕ := reduction ξ f
/-- Definition 9.5 (`def:shell-adjacent-exchange`, p. 175).
Part (8). Transport the grades and subtract the decrease at the selected vertical edge. -/
abbrev RepairGr (ξ : AdjShellExch) (f : Grading ξ.X) : Grading ξ.Y' := RepGr ξ f

/-- Definition 9.5 (`def:shell-adjacent-exchange`, p. 175).
Part (8). The repair level is the boundary balance before the exchange plus one. The quantity
h(ξ,f) is the grade of the exchanged vertical edge. -/
def RepairLevel (ξ : AdjShellExch) (f : Grading ξ.X) : ℤ :=
  KroneckerStack.credit
    ((KroneckerExplicitShellCorrespondence.gradedWord ξ.Y (sourceGrading ξ f)).take ξ.r)+1

/-- Corollary 9.8. Package the repaired grading, one-based repair index, and grade decrease. -/
def RepairData (ξ : AdjShellExch) (f : Grading ξ.X) : Grading ξ.Y' × ℕ × ℕ :=
  (RepairGr ξ f, RepairIdx ξ f, GradeDrop ξ f)

@[simp] theorem RepairData_formula (ξ : AdjShellExch) (f : Grading ξ.X) :
    RepairData ξ f = (RepairGr ξ f, RepairIdx ξ f, GradeDrop ξ f) := rfl

theorem RepairGr_connected_bound (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3) :
    ConnectedGrading (RepairGr ξ f) ∧ ∀ e, RepairGr ξ f e ≤ 3 :=
  KroneckerRepairGeometry.RepGr_connected_bound ξ f hf hb

theorem shell_vertical_count (ξ : AdjShellExch) :
    ξ.Y'.steps.count false = ξ.Y.steps.count false := by
  rw [(KroneckerExchangeTransport.shellPair ξ).target,
    (KroneckerExchangeTransport.shellPair ξ).source]
  change ((KroneckerExchangeTransport.shellPair ξ).pre ++ (!ξ.right) :: ξ.right ::
    (KroneckerExchangeTransport.shellPair ξ).post).count false =
    ((KroneckerExchangeTransport.shellPair ξ).pre ++ ξ.right :: (!ξ.right) ::
    (KroneckerExchangeTransport.shellPair ξ).post).count false
  cases ξ.right <;> simp [List.count_append]

theorem RepairIdx_bounds (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3) :
    RepairIdx ξ f ∈ Set.Icc 1 (ξ.Y.steps.count false) := by
  have hpos := (KroneckerRepairGeometry.RepGr_vertical_decrease ξ f hf hb).1
  refine ⟨hpos,?_⟩
  change (ξ.Y'.steps.take (position ξ f+1)).count false ≤ ξ.Y.steps.count false
  rw [←shell_vertical_count ξ]
  exact List.Sublist.count_le false (List.take_sublist _ _)

theorem GradeDrop_bounds (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3) :
    GradeDrop ξ f ∈ Set.Icc 0 3 :=
  ⟨Nat.zero_le _,(KroneckerRepairGeometry.RepGr_vertical_decrease ξ f hf hb).2.2⟩

/-- The complete target of Corollary 9.8 (`cor:adjacent-repair-map`, p. 181), in the natural grading/index model. -/
theorem RepairData_mem (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3) :
    RepairData ξ f ∈ Set.prod
      {g : Grading ξ.Y' | ConnectedGrading g ∧ ∀ e, g e ≤ 3}
      (Set.prod (Set.Icc 1 (ξ.Y.steps.count false)) (Set.Icc 0 3)) :=
  ⟨RepairGr_connected_bound ξ f hf hb,
    RepairIdx_bounds ξ f hf hb,GradeDrop_bounds ξ f hf hb⟩

/-- Definition 9.5(6). Grade s at the horizontal edge exchanged by ξ. Positions in gradedWord are
zero-based, whereas the manuscript's vertical ordinals are one-based. -/
def ExchangeGrade (ξ : AdjShellExch) (f : Grading ξ.X) : ℕ :=
  ((KroneckerExplicitShellCorrespondence.gradedWord ξ.Y (sourceGrading ξ f))[
    if ξ.right then ξ.r else ξ.r+1]?.getD (.H 0)).grade

/-- The set RepairCand_{ξ,f} of Definition 9.5 (`def:shell-adjacent-exchange`, p. 175), item 6. candidateOrdinals expresses its
counter recursion on zero-based edge positions and returns one-based vertical
ordinals. It uses the transported grading, before the grade reduction. -/
def RepairCandidates (ξ : AdjShellExch) (f : Grading ξ.X) : Set ℕ :=
  if ExchangeGrade ξ f = 0 then ∅ else
    KroneckerRepairGeometry.candidateOrdinals (ExchangeGrade ξ f-1) ξ.r
      (KroneckerExplicitShellCorrespondence.gradedWord ξ.Y'
        (KroneckerExchangeTransport.transportedShell ξ f))

/-- Literal piecewise rule of Definition 9.5 (`def:shell-adjacent-exchange`, p. 175), item 7, extended to all gradings using
the PDF's fallback j_ξ. Only its restriction to connected, bounded gradings is
identified with the internal total implementation. -/
def RepairIdx_pdf (ξ : AdjShellExch) (f : Grading ξ.X) : ℕ :=
  by
    classical
    exact if ξ.right = true ∧ 0 < ExchangeGrade ξ f ∧ (RepairCandidates ξ f).Nonempty
      then sInf (RepairCandidates ξ f) else ξ.j

/-- Lemma 9.6 (`lem:exchange-repair-index`, p. 176).
In the candidate case the selected ordinal is the least eligible one. -/
theorem RepairCandidates_isLeast (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3)
    (hr : ξ.right = true) (hs : 0 < ExchangeGrade ξ f) :
    IsLeast (RepairCandidates ξ f) (RepairIdx ξ f) := by
  obtain ⟨a,rfl⟩ := KroneckerRepairGeometry.colored_input ξ f hf hb
  have h := KroneckerRepairGeometry.geometric_index_least ξ a hr
    (by simpa [ExchangeGrade,hr] using hs)
  rw [RepairCandidates,ite_eq_right (Nat.ne_of_gt hs)]
  simpa [ExchangeGrade,hr] using h

private theorem fallback_ordinal (ξ : AdjShellExch) :
    (ξ.Y'.steps.take (ξ.r + if ξ.right then 1 else 2)).count false = ξ.j := by
  have ht (pre post : List Bool) (right : Bool) :
      ((pre ++ (!right) :: right :: post).take
        (pre.length + if right then 1 else 2)).count false = pre.count false+1 := by
    cases right <;> simp [List.take_length_add_append]
  rw [(KroneckerExchangeTransport.shellPair ξ).target,
    ←KroneckerExchangeTransport.shell_pair_position ξ]
  change (((KroneckerExchangeTransport.shellPair ξ).pre ++ (!ξ.right) :: ξ.right ::
    (KroneckerExchangeTransport.shellPair ξ).post).take
      ((KroneckerExchangeTransport.shellPair ξ).pre.length + if ξ.right then 1 else 2)).count false = _
  rw [ht]
  simp [KroneckerExchangeTransport.shellPair,AdjShellExch.j,List.count_append]

theorem RepairIdx_eq_pdf (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3) :
    RepairIdx ξ f = RepairIdx_pdf ξ f := by
  by_cases hr : ξ.right = true
  · by_cases hs : ExchangeGrade ξ f = 0
    · have hp : position ξ f = ξ.r := by
        have hs' : ((KroneckerExplicitShellCorrespondence.gradedWord ξ.Y
            (sourceGrading ξ f))[ξ.r]?.getD (.H 0)).grade = 0 := by
          simpa [ExchangeGrade,hr] using hs
        simp [position,KroneckerCanonicalExchange.repairPosition,hr,hs']
      rw [RepairIdx_pdf,ite_eq_right (by simp [hs])]
      change (ξ.Y'.steps.take (position ξ f+1)).count false = ξ.j
      rw [hp]
      simpa [hr] using fallback_ordinal ξ
    · have hspos : 0 < ExchangeGrade ξ f := Nat.pos_of_ne_zero hs
      have hmin := RepairCandidates_isLeast ξ f hf hb hr hspos
      rw [RepairIdx_pdf,ite_eq_left ⟨hr,hspos,⟨_,hmin.1⟩⟩]
      exact hmin.csInf_eq.symm
  · have hr' : ξ.right = false := Bool.eq_false_iff.mpr hr
    rw [RepairIdx_pdf,ite_eq_right (by simp [hr])]
    change (ξ.Y'.steps.take (position ξ f+1)).count false = ξ.j
    simp only [position,KroneckerCanonicalExchange.repairPosition,hr',Bool.false_eq_true,
      ite_false]
    simpa [hr',Nat.add_assoc] using fallback_ordinal ξ

open KroneckerDeckDimensionClasses KroneckerReducedColorWords
open KroneckerUniversalWordBaseProjection KroneckerManuscriptCoverParameters

/-! ## Dimension classes in the fixed word-cover implementation

These two sets use the project's fixed word cover. The definitions with an
arbitrary covering parameter p are in KroneckerManuscriptCoverClasses.
-/
/-- Definition 7.75. Deck orbits and stability weights. -/
def CovClass (a k : ℕ) : Set DimensionClass :=
  {q | ∃ d : Word →₀ ℕ, d.mapDomain baseVertex = pairDimension a (a+k) ∧
    Quotient.mk dimensionSetoid d = q}

/-- Definition 7.75. Deck orbits and stability weights. -/
def StCovClass (a k : ℕ) : Set DimensionClass :=
  {q | ∃ S : KroneckerManuscriptLocalizationIndex.Datum a (a+k),
    Quotient.mk dimensionSetoid S.val.1 = q}

theorem StCovClass_subset (a k : ℕ) : StCovClass a k ⊆ CovClass a k := by
  rintro q ⟨S,rfl⟩
  exact ⟨S.val.1,S.property.2.1,rfl⟩

/-- The manuscript-facing stable classes are exactly the index already used by
the localization proof, with its documented sign convention. -/
theorem StCovClass_eq_index (a k : ℕ) :
    StCovClass a k = KroneckerUniversalFixedStableIndex.FixedStableIndex
      (pairDimension a (a+k)) (negativeWeight a (a+k)) := by
  ext q
  constructor
  · rintro ⟨S,rfl⟩
    exact (KroneckerManuscriptLocalizationIndex.toIndex S).property
  · intro hq
    obtain ⟨S,hS⟩ := KroneckerManuscriptLocalizationIndex.toIndex_surjective a (a+k) ⟨q,hq⟩
    exact ⟨S, congrArg Subtype.val hS⟩

end KroneckerManuscriptCurrentNotation
