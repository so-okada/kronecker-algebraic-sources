import KroneckerSourceParameterGates
import KroneckerNaturalTightness
import KroneckerManuscriptClaimSpecializations
import KroneckerEndpointDifferences
import KroneckerExplicitWitnessHelpers
import KroneckerCyclicIntervalHelpers

/-! Section 2. Boundary k follows k edges. The edge at occurrence i is U_(i+1). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace KroneckerNaturalPathGradings
open KroneckerPaperPaths KroneckerBalanceTraceCorrespondence
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerExplicitWitnessHelpers
variable {P : TNEPath} (g : Grading P)

abbrev ownerIndex (p : Vertical P → Horizontal P) :=
  KroneckerPredecessor.extend (occurrenceWord g)
    (KroneckerPaperPathGradings.predecessorOccurrences (bounded g) p)

theorem owner_valid (p : Vertical P → Horizontal P) (hp : IsHPrecursor g p) :
    KroneckerPredecessor.ValidThrough (occurrenceWord g) (ownerIndex g p) P.steps.length :=
  (KroneckerPaperPathGradings.isPredecessor_iff (bounded g) p).mp
    ((KroneckerPaperPathGradings.isHPrecursor_iff (bounded g) p).mp hp)

theorem node_indices (p : Vertical P → Horizontal P) (x : Horizontal P) (v : Vertical P) :
    IsNode g p x v ↔ KroneckerPredecessor.IsNode (occurrenceWord g) (ownerIndex g p)
      ((edgeEquiv P).symm x.val) ((edgeEquiv P).symm v.val) :=
  KroneckerPaperPathGradings.isNode_iff (bounded g) p x v

private theorem bal (k : ℕ) (hk : k ≤ P.steps.length) :
    KroneckerPredecessor.balance (occurrenceWord g) k =
      bBal g ⟨k,Nat.lt_succ_of_le hk⟩ := by
  have he : occurrenceWord g = KroneckerPaperTraceBridge.sample (geometricTrace g)
      P.steps.length := geometricWord_eq g
  rw [he]
  exact KroneckerPaperConnected.finite_balance_eq hk

private theorem horiz (i : Edge P) :
    KroneckerPredecessor.IsHorizontal (occurrenceWord g) i ↔ P.steps.get i = true :=
  KroneckerPaperPathGradings.occurrenceWord_horizontal (bounded g) i

private theorem occurrence_grade_eq (i : Edge P) :
    (occurrenceWord g i).grade = g (edgeEquiv P i) :=
  KroneckerPaperPathGradings.occurrenceWord_grade (bounded g) i

/-- Lemma 2.26 (`lem:explicit-compatibility-witness`, p. 20).
Claim (1). Compute the change of boundary balance at a single edge. -/
theorem bBal_increment (i : Edge P) :
    bBal g ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ -
      bBal g ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ =
      if P.steps.get i then 1 else -(g (edgeEquiv P i) : ℤ) := by
  change KroneckerCompatibility.balance (geometricTrace g) (i.val+1) -
    KroneckerCompatibility.balance (geometricTrace g) i.val = _
  rw [KroneckerCompatibility.balance_step, add_sub_cancel_left, trace_at]
  split <;> rfl

private theorem between (r s j : Edge P) (hrs : r.val ≤ s.val) :
    edgeEquiv P j ∈ cyclicNE P r s ↔ r.val ≤ j.val ∧ j.val ≤ s.val := by
  rw [mem_cyclicNE]
  constructor
  · rintro ⟨k,h⟩
    have hk := k.isLt
    simp only [cyclicLength,ite_eq_left hrs] at hk
    have h' := congrArg Fin.val ((edgeEquiv P).injective h)
    rw [cyclicIndex, dite_eq_left (show r.val + k.val < P.steps.length by omega)] at h'
    dsimp only at h'
    omega
  · rintro ⟨hl,hu⟩
    refine ⟨⟨j.val-r.val,by simp only [cyclicLength,ite_eq_left hrs]; omega⟩,?_⟩
    apply congrArg (edgeEquiv P)
    apply Fin.ext
    simp only [cyclicIndex,Nat.add_sub_of_le hl,dite_eq_left j.isLt]

/-- Lemma 2.26 (`lem:explicit-compatibility-witness`, p. 20).
Claim (2). The minimum gives the one-based position of the compatibility witness. -/
theorem first_crossing_witness (r s : Edge P) (hrs : r.val < s.val)
    (hs : P.steps.get s = false) (hg : 0 < g (edgeEquiv P s))
    (hb : bBal g ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩ ≤
      bBal g ⟨s.val+1,Nat.succ_lt_succ s.isLt⟩) :
    ∃ hJ : (crossingSet (occurrenceWord g) r s).Nonempty, ∃ t : Edge P,
      t.val+1 = (crossingSet (occurrenceWord g) r s).min' hJ ∧
      P.steps.get t = true ∧
      bBal g ⟨t.val,Nat.lt_succ_of_lt t.isLt⟩ = bBal g ⟨s.val+1,Nat.succ_lt_succ s.isLt⟩ ∧
      bBal g ⟨t.val+1,Nat.succ_lt_succ t.isLt⟩ =
        bBal g ⟨s.val+1,Nat.succ_lt_succ s.isLt⟩ + 1 ∧
      EGrDiff g (edgeEquiv P t) (edgeEquiv P s) = 0 ∧ VWitness g r s t := by
  have hb' : KroneckerPredecessor.baseline (occurrenceWord g) r ≤
      KroneckerPredecessor.balance (occurrenceWord g) (s.val+1) := by
    rw [KroneckerPredecessor.baseline,bal g _ r.isLt,bal g _ s.isLt]
    exact hb
  have hJ := crossing_nonempty hrs (by rw [horiz g,hs]; decide)
    (by rw [occurrence_grade_eq g]; exact hg) hb'
  obtain ⟨hl,hu,hh,hb₀,hb₁⟩ := first_crossing hJ hb'
  let j := (crossingSet (occurrenceWord g) r s).min' hJ
  change r.val+1 < j at hl
  change j ≤ s.val at hu
  let t : Edge P := ⟨j-1,by omega⟩
  have ht : t.val+1 = j := by dsimp [t]; omega
  have hrt : r.val < t.val := by omega
  have hts : t.val ≤ s.val := by omega
  have hhor := (horiz g t).mp (hh t.isLt)
  have hzero : bBal g ⟨t.val,Nat.lt_succ_of_lt t.isLt⟩ =
      bBal g ⟨s.val+1,Nat.succ_lt_succ s.isLt⟩ := by
    rw [←bal g _ t.isLt.le,←bal g _ s.isLt]
    exact hb₀
  have hd : EGrDiff g (edgeEquiv P t) (edgeEquiv P s) = 0 := by
    rw [EGrDiff_bBal g t s hts,hzero,sub_self]
  refine ⟨hJ,t,ht,hhor,hzero,?_,hd,(vWitness_iff_EGrDiff_zero _ _ _ _).mpr
    ⟨(between r s t hrs.le).mpr ⟨hrt.le,hts⟩,hhor,fun h => (ne_of_gt hrt) (congrArg Fin.val h),hd⟩⟩
  rw [←bal g _ t.isLt,←bal g _ s.isLt,Nat.succ_eq_add_one,ht]
  exact hb₁

theorem NGrDiff_interval (r j : Edge P) (hrj : r.val ≤ j.val) :
    NGrDiff g (edgeEquiv P r) (edgeEquiv P j) =
      (KroneckerPredecessor.intervalVerticalCount (occurrenceWord g) r.val (j.val+1) : ℤ) -
      (KroneckerPredecessor.intervalHorizontalGrade (occurrenceWord g) r.val (j.val+1) : ℤ) := by
  have he : occurrenceWord g = KroneckerPaperTraceBridge.sample (geometricTrace g)
      P.steps.length := geometricWord_eq g
  have hd := KroneckerCyclicIntervalHelpers.debt_interval_counts (geometricTrace g)
    (show r.val ≤ j.val+1 by omega) (show j.val+1 ≤ P.steps.length from j.isLt)
  rw [NGrDiff_debt, show r.val + cyclicLength r j = j.val+1 by
    simp only [cyclicLength,ite_eq_left hrj]; omega, he]
  unfold KroneckerPaperTraceBridge.sample
  omega

/-- Lemma 2.25 (`lem:node-debt-sum`, p. 19).
Claim (2). The node ends at the first closing edge of the horizontal shadow. -/
theorem node_first_shadow (p : Vertical P → Horizontal P) (hp : IsHPrecursor g p)
    (x : Horizontal P) (v : Vertical P) (hn : IsNode g p x v) :
    FirstHShadow g ((edgeEquiv P).symm x.val) ((edgeEquiv P).symm v.val) := by
  let r := (edgeEquiv P).symm x.val
  let s := (edgeEquiv P).symm v.val
  have h := (node_indices g p x v).mp hn
  have hv := owner_valid g p hp
  have hrs : r.val < s.val := h.start_lt_end hv
  refine ⟨x.property,(hCloses_iff_NGrDiff_zero g r s).mpr ⟨v.property,?_⟩,?_⟩
  · rw [NGrDiff_interval g r s hrs.le,h.horizontal_shadow_equality hv,sub_self]
  · intro w hw
    have hz := ((hCloses_iff_NGrDiff_zero g r w).mp hw).2
    change cyclicLength r s ≤ cyclicLength r w
    simp only [cyclicLength,ite_eq_left hrs.le]
    split
    · rename_i hrw
      by_contra hlt
      have hlt' : w.val+1 ≤ s.val := by omega
      have hi := h.horizontal_shadow_prefix hv (k:=w.val+1) (Nat.lt_succ_of_le hrw) hlt'
      rw [NGrDiff_interval g r w hrw] at hz
      change KroneckerPredecessor.intervalVerticalCount (occurrenceWord g) r.val (w.val+1) <
        KroneckerPredecessor.intervalHorizontalGrade (occurrenceWord g) r.val (w.val+1) at hi
      omega
    · omega

/-- Lemma 2.26 (`lem:explicit-compatibility-witness`, p. 20).
Claim (3). The first failure furnishes a pair without a compatibility witness. -/
theorem first_failure_no_witness (p : Vertical P → Horizontal P) (hp : IsHPrecursor g p)
    (hn : ∀ x : Horizontal P, 0 < g x.val → ∃ v, IsNode g p x v)
    (hS : (failureSet (occurrenceWord g) (ownerIndex g p)).Nonempty) :
    let s := (failureSet (occurrenceWord g) (ownerIndex g p)).min' hS
    let r := ownerIndex g p s
    let z := bBal g ⟨s.val+1,Nat.succ_lt_succ s.isLt⟩
    P.steps.get r = true ∧ P.steps.get s = false ∧ r.val < s.val ∧
    0 < g (edgeEquiv P r) ∧ 0 < g (edgeEquiv P s) ∧
    (∀ k : Fin (P.steps.length+1), r.val+1 ≤ k.val → k.val ≤ s.val →
      z < bBal g ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩ ∧
        bBal g ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩ ≤ bBal g k) ∧
    (∀ j : Edge P, r.val < j.val → j.val < s.val → P.steps.get j = true →
      EGrDiff g (edgeEquiv P j) (edgeEquiv P s) = z - bBal g ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩ ∧
      EGrDiff g (edgeEquiv P j) (edgeEquiv P s) < 0) ∧
    (∀ j : Edge P, r.val < j.val → j.val < s.val → P.steps.get j = false →
      NGrDiff g (edgeEquiv P r) (edgeEquiv P j) < 0) ∧
    ¬ ∃ j, HWitness g r s j ∨ VWitness g r s j := by
  have nodes : ∀ x, KroneckerPredecessor.IsHorizontal (occurrenceWord g) x →
      0 < (occurrenceWord g x).grade →
      ∃ t, KroneckerPredecessor.IsNode (occurrenceWord g) (ownerIndex g p) x t := by
    intro i hi hpos
    rw [occurrence_grade_eq] at hpos
    let x := horizontalAt i ((horiz g i).mp hi)
    obtain ⟨v,hv⟩ := hn x hpos
    have h := (node_indices g p x v).mp hv
    have he : (edgeEquiv P).symm x.val = i := (edgeEquiv P).symm_apply_apply i
    rw [he] at h
    exact ⟨_,h⟩
  dsimp only
  set s := (failureSet (occurrenceWord g) (ownerIndex g p)).min' hS
  set r := ownerIndex g p s
  obtain ⟨hr,hs,hrs,hgr,hgs,hb,he,hv⟩ := first_failure_contract (owner_valid g p hp) nodes hS
  have hrt : P.steps.get r = true := (horiz g r).mp hr
  have hsf : P.steps.get s = false := Bool.eq_false_iff.mpr (fun h => hs ((horiz g s).mpr h))
  have hlt : r.val < s.val := hrs
  have east (j : Edge P) (hj : r.val < j.val) (hk : j.val < s.val) (h : P.steps.get j = true) :
      EGrDiff g (edgeEquiv P j) (edgeEquiv P s) < 0 := by
    rw [EGrDiff_bBal g j s hk.le,←bal g _ s.isLt,←bal g _ j.isLt.le]
    exact he j hj hk ((horiz g j).mpr h)
  have north (j : Edge P) (hj : r.val < j.val) (hk : j.val < s.val) (h : P.steps.get j = false) :
      NGrDiff g (edgeEquiv P r) (edgeEquiv P j) < 0 := by
    rw [NGrDiff_interval g r j hj.le]
    exact hv j hj hk (by rw [horiz g,h]; decide)
  refine ⟨hrt,hsf,hlt,by rw [←occurrence_grade_eq g r]; exact hgr,by rw [←occurrence_grade_eq g s]; exact hgs,?_,
    fun j hj hk h => ⟨EGrDiff_bBal g j s hk.le,east j hj hk h⟩,north,?_⟩
  · intro k hk hk'
    have h := hb k.val hk hk'
    change KroneckerPredecessor.balance (occurrenceWord g) (s.val+1) <
      KroneckerPredecessor.balance (occurrenceWord g) (r.val+1) ∧
      KroneckerPredecessor.balance (occurrenceWord g) (r.val+1) ≤
      KroneckerPredecessor.balance (occurrenceWord g) k.val at h
    rw [bal g _ s.isLt,bal g _ r.isLt,bal g _ (Nat.le_of_lt_succ k.isLt)] at h
    exact h
  · rintro ⟨j,h|h⟩
    · obtain ⟨hm,hj,hne,hz⟩ := (hWitness_iff_NGrDiff_zero g r s j).mp h
      obtain ⟨hl,hu⟩ := (between r s j hlt.le).mp hm
      have hne' : r ≠ j := by intro h; rw [h] at hrt; exact (by decide : true ≠ false) (hrt.symm.trans hj)
      exact (north j (lt_of_le_of_ne hl (fun h => hne' (Fin.ext h)))
        (lt_of_le_of_ne hu (fun h => hne (Fin.ext h))) hj).ne hz
    · obtain ⟨hm,hj,hne,hz⟩ := (vWitness_iff_EGrDiff_zero g r s j).mp h
      obtain ⟨hl,hu⟩ := (between r s j hlt.le).mp hm
      have hne' : j ≠ s := by intro h; rw [h] at hj; exact (by decide : true ≠ false) (hj.symm.trans hsf)
      exact (east j (lt_of_le_of_ne hl (fun h => hne (Fin.ext h.symm)))
        (lt_of_le_of_ne hu (fun h => hne' (Fin.ext h))) hj).ne hz
end KroneckerNaturalPathGradings

namespace KroneckerNaturalPathGradings
open KroneckerSourceMaximalPath KroneckerDyck

theorem maximalDyckPath_highest {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ shape : ℕ → Bool, (maximalDyckPath a b).steps = shapePrefix shape (a+b) ∧
      Maximal a b shape :=
  ⟨pathShape a b,rfl,dyck_maximal ha hb⟩

end KroneckerNaturalPathGradings
