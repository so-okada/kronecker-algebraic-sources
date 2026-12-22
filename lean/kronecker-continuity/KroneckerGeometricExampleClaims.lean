import KroneckerExampleRemainingDetails
import KroneckerGeometricNodeClaims
import KroneckerRepairGeometry

/-!
# Checks on the path examples

The input tables, path geometry and shell labels cover Examples 2.5, 2.11, 2.36 and 3.9.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace KroneckerGeometricExampleClaims
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerManuscriptExamples
open KroneckerExampleRemainingDetails KroneckerExplicitShellCorrespondence
open KroneckerManuscriptShell KroneckerManuscriptCurrentExamples
open KroneckerPaperPathGradings (edgeIndex Horizontal Vertical nodePath)
open KroneckerBalanceTraceCorrespondence (horizontalAt connected_precursor)
open KroneckerRepairGeometry (gradedWord_boundary)

private def north {P : TNEPath} (i : Edge P) (h : P.steps.get i = false) : Vertical P :=
  ⟨edgeEquiv P i,by simpa using h⟩

def U := ofSteps [true,true,false,false,false] 0
def g : Grading U := fun e => if edgeIndex e = 0 then 2 else if edgeIndex e = 1 then 1 else 0

private theorem occurrence_U : occurrenceWord g = predecessorWord := by
  funext i
  simp only [occurrenceWord,g,edgeIndex,Equiv.symm_apply_apply]
  change Fin 5 at i
  fin_cases i <;> rfl

/-- Example 2.11. The horizontal precursor assignment for the displayed grading. -/
theorem precursor_example :
    ∃ p, IsHPrecursor g p ∧
      (p (north (P:=U) (2 : Fin 5) rfl)).val = edgeEquiv U (1 : Fin 5) ∧
      (p (north (P:=U) (3 : Fin 5) rfl)).val = edgeEquiv U (0 : Fin 5) ∧
      (p (north (P:=U) (4 : Fin 5) rfl)).val = edgeEquiv U (0 : Fin 5) := by
  have hex : ∃ p, IsHPrecursor g p := by
    rw [hPrecursor_exists_iff,occurrence_U]
    exact KroneckerPredecessor.valid_implies_prefix_inequalities _ _ example_predecessor_valid
  obtain ⟨p,hp⟩ := hex
  have h := owner_valid g p hp
  rw [occurrence_U] at h
  obtain ⟨ha,hb,hc⟩ := example_predecessor_values _ h
  have he (i : Edge U) (hi : U.steps.get i = false) :
      (p (north i hi)).val = edgeEquiv U (ownerIndex g p i) := by
    have hu := owner_edge g p (north i hi)
    simp only [north,Equiv.symm_apply_apply] at hu ⊢
    rw [hu,Equiv.apply_symm_apply]
  exact ⟨p,hp,(he (2 : Fin 5) rfl).trans (congrArg (edgeEquiv U) ha),
    (he (3 : Fin 5) rfl).trans (congrArg (edgeEquiv U) hb),(he (4 : Fin 5) rfl).trans (congrArg (edgeEquiv U) hc)⟩

def X := runPath [1,1] 0
def f : Grading X := fun e => if edgeIndex e = 0 then 2 else 0

private theorem sample_X : occurrenceWord f = shellWord := by
  funext i
  simp only [occurrenceWord,f,edgeIndex,Equiv.symm_apply_apply]
  change Fin 4 at i
  fin_cases i <;> rfl

private theorem word_X : gradedWord X f = shellInput := by
  unfold gradedWord
  simp only [f,edgeIndex,Equiv.symm_apply_apply]
  rfl

theorem input_connected : f ∈ G_h X 3 ∧ ConnectedGrading f ∧ Surp X f = 1 := by
  refine ⟨fun e => ?_,?_⟩
  · unfold f; split <;> decide
  · have h := shell_input_connected
    rw [←word_X] at h
    exact connected_of_gradedWord X f h

theorem input_balances (i : Fin 5) :
    bBal f i = (![0,1,1,2,2] : Fin 5 → ℤ) i := by
  rw [←gradedWord_boundary,word_X]
  fin_cases i <;> decide

theorem input_edges :
    eBal f (edgeEquiv X (0 : Fin 4)) = 1 ∧ eBal f (edgeEquiv X (1 : Fin 4)) = 1 ∧
    eBal f (edgeEquiv X (3 : Fin 4)) = 2 := by
  simp only [eBal,Equiv.symm_apply_apply,input_balances]
  exact ⟨rfl,rfl,rfl⟩

theorem input_node :
    let x := horizontalAt (Y:=X) (0 : Fin 4) rfl
    let v := north (P:=X) (3 : Fin 4) rfl
    ∃ p, IsHPrecursor f p ∧ p (north (P:=X) (1 : Fin 4) rfl) = x ∧ p v = x ∧
      IsNode f p x v ∧ nodePath x v = X := by
  let x := horizontalAt (Y:=X) (0 : Fin 4) rfl
  let v := north (P:=X) (3 : Fin 4) rfl
  obtain ⟨p,hp⟩ := connected_precursor f input_connected.2.1
  have h := owner_valid f p hp
  rw [sample_X] at h
  have he := KroneckerPredecessor.valid_unique _ _ _ h shell_precursor_valid
  have hv (i : Edge X) (hi : X.steps.get i = false) : p (north i hi) = x := by
    apply Subtype.ext
    apply (edgeEquiv X).symm.injective
    rw [←owner_edge f p]
    simp only [north,x,horizontalAt,Equiv.symm_apply_apply]
    refine he i i.isLt ?_
    rw [←sample_X, show occurrenceWord f = KroneckerPaperPathGradings.occurrenceWord
      (bounded f) from rfl,KroneckerPaperPathGradings.occurrenceWord_horizontal,hi]
    decide
  refine ⟨p,hp,hv (1 : Fin 4) rfl,hv (3 : Fin 4) rfl,?_,?_⟩
  · rw [node_indices,sample_X]
    simp only [horizontalAt,north,Equiv.symm_apply_apply]
    exact ⟨shell_node_full.1.start_horizontal,shell_node_full.1.end_vertical,
      he (3 : Fin 4) (by decide) (by decide),
      (KroneckerPredecessor.load_congr _ _ _ he (0 : Fin 4)).trans shell_node_full.1.saturated,
      fun w _ _ => Nat.le_of_lt_succ w.isLt⟩
  · simp only [nodePath,edgeIndex,horizontalAt,north,Equiv.symm_apply_apply]
    apply TNEPath.ext <;> rfl

/-- Example 3.9. The shell path and grades for the preserving and draining choices. -/
theorem shell_outputs (ε : ℕ) (hε : ε ≤ 1) :
    let y := path X 1 1
    let q := GShell X f 1 1 1 ε
    y = runPath [1,1,1,1] 0 ∧
    gradedWord y q = [.H 2,.V 0,.H 2,.V 0,.H 0,.V 0,.H 0,.V (2+ε)] ∧
    q ∈ G_h y 3 ∧ ConnectedGrading q ∧ Surp y q = 1 - (ε:ℤ) := by
  have hw := shell_encoding X f 1 1 ε (by decide) [(shellInput,1)] (by simp [word_X])
  refine ⟨by apply TNEPath.ext <;> rfl, hw.trans (shell_grades ε),
    GShell_bound X f input_connected.1 1 1 1 ε (by decide) (by decide) (by omega),?_⟩
  have hc : KroneckerStack.Connected 3 (KroneckerManuscriptShell.Shell [(shellInput,1)] 1 1 ε)
      (1-ε) := by
    interval_cases ε
    · exact shell_preserving_connected
    · exact shell_draining_connected
  rw [←hw] at hc
  obtain ⟨hc',hs⟩ := connected_of_gradedWord _ _ hc
  exact ⟨hc',hs.trans (by omega)⟩

/-- Read both input rows in edge order, including the one-based color numbers. -/
theorem balance_input_table :
    balancePath.steps = [true,true,false,true,false] ∧
    List.ofFn (fun i : Fin 5 => (balanceGrades i).val) = [2,0,1,1,2] ∧
    List.ofFn (fun i : Fin 5 => (balanceColors i).val) = [3,1,2,1,3] := by
  exact ⟨rfl,rfl,rfl⟩

/-- The grades come from the geometric grading used by the precursor proof. -/
theorem precursor_input_table :
    U.steps = [true,true,false,false,false] ∧
    List.ofFn (fun i => (occurrenceWord g i).grade) = [2,1,0,0,0] := by
  rw [occurrence_U]
  exact ⟨rfl,rfl⟩

/-- The thin extension adds two north steps. The table includes all axis levels of the figure. -/
theorem frame_figure :
    (maximalDyckPath 3 7).steps = (runPath [2,2,1] 0).steps ++ [false,false] ∧
    (List.range 11).map (vertex (maximalDyckPath 3 7)) =
      [(0,0),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,4),(3,5),(3,6),(3,7)] ∧
    (5/3 : ℝ)*0 = 0 ∧ (5/3 : ℝ)*3 = 5 := by
  exact ⟨by decide,by decide,by norm_num,by norm_num⟩

theorem frame_binomials :
    Nat.choose 3 4 = 0 ∧ Nat.choose 3 5 = 0 ∧
    Nat.choose 3 3 * (Nat.choose 3 2)^2 = 9 ∧ 9 = 3 * 3 := by decide

theorem input_arithmetic :
    Surp X f = 2 - 1 - (0 + 0 : ℤ) ∧ (2 : ℤ) - 1 - (0 + 0) = 1 ∧
    eBal f (edgeEquiv X (0 : Fin 4)) ≤ eBal f (edgeEquiv X (1 : Fin 4)) ∧
    1 ≤ eBal f (edgeEquiv X (3 : Fin 4)) := by
  rw [input_connected.2.2,input_edges.1,input_edges.2.1,input_edges.2.2]
  norm_num

/-- The three panels list grades of the input and the two actual shell outputs in edge order. -/
theorem shell_figure_labels :
    (gradedWord X f).map KroneckerStack.Edge.grade = [2,0,0,0] ∧
    (gradedWord (path X 1 1) (GShell X f 1 1 1 0)).map KroneckerStack.Edge.grade =
      [2,0,2,0,0,0,0,2] ∧
    (gradedWord (path X 1 1) (GShell X f 1 1 1 1)).map KroneckerStack.Edge.grade =
      [2,0,2,0,0,0,0,3] := by
  rw [word_X,(shell_outputs 0 (by decide)).2.1,(shell_outputs 1 (by decide)).2.1]
  exact ⟨rfl,rfl,rfl⟩

open KroneckerExample25 in
/-- Read the first two north grades and both triples in the manuscript's order. -/
theorem frame_table_rows :
    [g0,g1,g2,g3,g4,g5].map (fun d =>
      [(d 1).val,(d 2).val,(d 0).val,(d 3).val,(d 6).val,(d 4).val,(d 5).val,(d 7).val]) =
    [[0,0,3,2,0,0,0,2],[0,0,4,1,0,0,0,2],[0,0,4,1,0,0,1,1],
     [0,0,5,0,0,0,0,2],[0,0,5,0,0,1,0,1],[0,0,5,0,0,0,1,1]] := by rfl

end KroneckerGeometricExampleClaims
