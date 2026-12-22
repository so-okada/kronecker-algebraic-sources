import KroneckerManuscriptCurrentNotation
import KroneckerRootCrossRatioOrbit

/-!
# Interior conditions for the repair operation

Manuscript references include Lemma 5.4, Lemma 9.6, Lemma 10.2.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace KroneckerManuscriptCurrentNotation

theorem RatRunLen_first (p q : ℕ) (hs : 1 ≤ (p : ℝ)/q) :
    (RatRunLen p q 1 : ℤ) = ⌊(p : ℝ)/q⌋ := by
  simpa [RatRunLen] using MechRunLen_formula ((p : ℝ)/q) 0 1 hs le_rfl

open KroneckerEndpointRoots KroneckerRootCrossRatio

theorem endpoint_chain {m : ℝ} (hm : 2 < m) :
    0 < lowerRoot m ∧ lowerRoot m < 1 ∧ 1 < m - 1 ∧ m - 1 < upperRoot m ∧ upperRoot m < m :=
  ⟨lowerRoot_positive hm, lowerRoot_lt_one hm, by linarith, upperRoot_gt_m_sub_one hm,
    by linarith [lowerRoot_positive hm, root_sum m]⟩

theorem EndRatio_values {m : ℝ} (hm : 2 < m) :
    ratio m 1 = lowerRoot m ∧ ratio m (m-1) = upperRoot m := by
  unfold ratio
  constructor
  · apply (div_eq_iff (sub_pos.mpr (one_lt_upperRoot hm)).ne').mpr
    rw [mul_sub, root_product hm.le, mul_one]
  · apply (div_eq_iff (sub_pos.mpr (upperRoot_gt_m_sub_one hm)).ne').mpr
    rw [show upperRoot m - (m-1) = 1 - lowerRoot m by linarith [root_sum m],
      mul_sub, mul_one, mul_comm (upperRoot m) (lowerRoot m), root_product hm.le]
    linarith [root_sum m]

open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerExplicitShellCorrespondence
open KroneckerManuscriptExchangeDefinitions KroneckerExchangeRepairCorrespondence
open KroneckerRepairIndexCorrespondence KroneckerRepairGeometry KroneckerCanonicalExchange
open KroneckerExchangeTransport

private def horizontal : KroneckerStack.Edge → Bool
  | .H _ => true
  | .V _ => false

private theorem directions (X : TNEPath) (f : Grading X) :
    (gradedWord X f).map horizontal = X.steps := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, gradedWord, List.getElem_ofFn]
    cases X.steps[i] <;> simp [horizontal]

private theorem splitEN (P Q : List Bool) (xs : List KroneckerStack.Edge)
    (hs : xs.map horizontal = P ++ true :: false :: Q) :
    ∃ pre g h es, xs = pre ++ .H g :: .V h :: es ∧
      pre.length = P.length ∧ es.length = Q.length := by
  induction P generalizing xs with
  | nil =>
    match xs with
    | [] => simp at hs
    | [_] => simp at hs
    | x :: y :: es =>
      cases x <;> cases y <;> simp [horizontal] at hs
      exact ⟨[], _, _, es, rfl, rfl, by simpa using congrArg List.length hs⟩
  | cons b P ih =>
    cases xs with
    | nil => simp at hs
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hs
      obtain ⟨pre,g,h,es,rfl,hp,he⟩ := ih xs hs.2
      exact ⟨x :: pre,g,h,es,rfl,by simp [hp],he⟩

private theorem interior_position (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hr : ξ.right = true) (hs : 0 < ExchangeGrade ξ f) :
    ξ.r + 2 ≤ position ξ f ∧ position ξ f < (ξ.u.val + 1) + 1 + ξ.X'.steps.length := by
  have hn := KroneckerPaperConnected.connected_nodeRun hf
  rw [← gradedWord_trace] at hn
  have hnode := hn
  obtain ⟨r,rest,hw,_⟩ := hnode
  have hd := directions ξ.X f
  rw [hw, ξ.source_steps, hr] at hd
  obtain ⟨pre,g,h,es,ht,hp,he⟩ := splitEN ξ.P ξ.Q rest (by
    simpa [horizontal, List.append_assoc] using hd)
  rw [ht] at hw
  rw [hw] at hn
  let u := ξ.u.val+1
  let v := ξ.v.val+1
  have hpre : ξ.r = (geometricShellPrefix u r pre).length := by
    simp [AdjShellExch.r, geometricShellPrefix, u, hp]
    omega
  have hw' : gradedWord ξ.Y (sourceGrading ξ f) =
      geometricShellPrefix u r pre ++ .H g :: .V h :: (es ++ geometricShellPost v) := by
    unfold sourceGrading AdjShellExch.Y
    rw [gradedWord_shell _ _ _ _ _ _ (by omega), hw]
    simp [geometricShellPrefix, geometricShellPost, u, v, List.append_assoc]
  have hg : ExchangeGrade ξ f = g := by
    unfold ExchangeGrade
    rw [hr, hw', hpre]
    simp [KroneckerStack.Edge.grade]
  rw [hg] at hs
  cases g with
  | zero => omega
  | succ g =>
    obtain ⟨k,hk,_,_,hm⟩ := connected_node_candidate_localized hn (geometricShellPost v)
    have hpos : position ξ f = ξ.r+2+k := by
      unfold position
      rw [hr, hw', hpre, repairPosition_right]
      simp [hm]
    rw [hpos]
    simp [AdjShellExch.X', KroneckerExchangePath.targetPath, KroneckerExchangePath.sourcePath,
      hr, AdjShellExch.r]
    omega

/-- Lemma 9.6(2b). The zero-based position belongs to the copy of X' in Y'.
Counting vertical steps through that edge gives the one-based PDF ordinal. -/
theorem repair_index_interior (ξ : AdjShellExch) (f : Grading ξ.X)
    (hf : ConnectedGrading f) (hb : ∀ e, f e ≤ 3)
    (hr : ξ.right = true) (hs : 0 < ExchangeGrade ξ f) :
    (ξ.u.val + 1) + 1 ≤ position ξ f ∧ ξ.r + 2 ≤ position ξ f ∧
    position ξ f < (ξ.u.val + 1) + 1 + ξ.X'.steps.length ∧
    ξ.Y'.steps[position ξ f]? = some false ∧
    (ξ.Y'.steps.take (position ξ f + 1)).count false = RepairIdx_pdf ξ f := by
  obtain ⟨hl,hu⟩ := interior_position ξ f hf hr hs
  refine ⟨by unfold AdjShellExch.r at hl; omega, hl, hu, ?_, (RepairIdx_eq_pdf ξ f hf hb).trans rfl⟩
  obtain ⟨a,rfl⟩ := colored_input ξ f hf hb
  obtain ⟨h,hh⟩ := (geometric_position_ordinal ξ a).1
  rw [← directions ξ.Y' (transportedShell ξ a.2.val.1), List.getElem?_map, hh]
  rfl

end KroneckerManuscriptCurrentNotation
