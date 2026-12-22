import KroneckerManuscriptCurrentNotation
import KroneckerManuscriptExamples
import KroneckerExample25Count
import KroneckerManuscriptShell
import KroneckerBinaryInsertionExchange

/-!
# Calculations for the manuscript examples

These declarations calculate frame words, shell balances, rational runs,
zero-sum coordinates, and binary exchanges. They check the stated calculations, not every
assertion of the accompanying prose.

PDF references:
- Example 2.36 (`ex:small-frame`, p. 37)
- Example 3.9 (`ex:shell-preserving-draining`, p. 44)
- Example 5.5 (`ex:rational-run-five-thirds`, p. 77)
- Example 7.34 (`ex:zero-sum-two-sinks`, p. 113)
- Example 9.16 (`ex:binary-two-exchanges`, p. 187)
-/
set_option autoImplicit false
namespace KroneckerManuscriptCurrentExamples
open KroneckerStack

/-- Example 2.36 (`ex:small-frame`, p. 37): the actual frame word for (2,5). -/
theorem frame_two_five : KroneckerFrameBadDensity.frameWord 2 5 3 = [2,2,1] :=
  KroneckerExample25.frame_word

/-- Each of the six printed rows is connected, at a grade bound admitting all rows.
This assertion does not claim that the list is exhaustive. -/
theorem frame_rows_connected :
    Connected 5 [.H 3,.V 0,.V 0,.H 2,.V 0,.V 0,.H 0,.V 2] 0 ∧
    Connected 5 [.H 4,.V 0,.V 0,.H 1,.V 0,.V 0,.H 0,.V 2] 0 ∧
    Connected 5 [.H 4,.V 0,.V 0,.H 1,.V 0,.V 1,.H 0,.V 1] 0 ∧
    Connected 5 [.H 5,.V 0,.V 0,.H 0,.V 0,.V 0,.H 0,.V 2] 0 ∧
    Connected 5 [.H 5,.V 0,.V 0,.H 0,.V 1,.V 0,.H 0,.V 1] 0 ∧
    Connected 5 [.H 5,.V 0,.V 0,.H 0,.V 0,.V 1,.H 0,.V 1] 0 := by
  unfold Connected
  decide

def shellInput : List Edge := [.H 2,.V 0,.H 0,.V 0]

theorem shell_input_connected : Connected 3 shellInput 1 := by
  unfold Connected
  decide

theorem shell_input_balances :
    (List.range 5).map (fun j => credit (shellInput.take j)) = [0,1,1,2,2] := by decide

theorem shell_grades (ε : ℕ) :
    KroneckerManuscriptShell.Shell [(shellInput,1)] 1 1 ε =
      [.H 2,.V 0,.H 2,.V 0,.H 0,.V 0,.H 0,.V (2+ε)] := rfl

theorem shell_preserving_connected :
    Connected 3 (KroneckerManuscriptShell.Shell [(shellInput,1)] 1 1 0) 1 := by
  unfold Connected
  decide

theorem shell_draining_connected :
    Connected 3 (KroneckerManuscriptShell.Shell [(shellInput,1)] 1 1 1) 0 := by
  unfold Connected
  decide

noncomputable section
open KroneckerMechanicalWords

/-- Example 5.5: all three intercepts, using the actual mechanical-word definition. -/
theorem rational_intercept_table :
    mechanicalWord (5/3) 0 0 3 = [1,2,2] ∧
    mechanicalWord (5/3) (1/3) 0 3 = [2,1,2] ∧
    mechanicalWord (5/3) (2/3) 0 3 = [2,2,1] := by
  norm_num [mechanicalWord, natRun, KroneckerMechanicalRuns.mechanicalRun,
    KroneckerMechanicalRuns.mechanicalPrefix, List.range_succ]

/-- Example 7.34 (`ex:zero-sum-two-sinks`, p. 113): every vector in the printed kernel has the unique coordinates
(t,-t). This checks the coordinate description, not the whole stability argument. -/
theorem zero_sum_coordinates (z : Fin 2 → ℂ) :
    z 0 + z 1 = 0 ↔ ∃! t : ℂ, z = ![t,-t] := by
  constructor
  · intro h
    refine ⟨z 0, ?_, ?_⟩
    · funext i
      fin_cases i
      · simp
      · change z 1 = -z 0
        linear_combination h
    · intro t ht
      have he := congrFun ht 0
      simpa using he.symm
  · rintro ⟨t,rfl,_⟩
    simp

end

open KroneckerBinaryPrefixSum KroneckerBinaryPrefixArea
open KroneckerBinarySwapPrograms KroneckerBinarySwapRuns

def binaryZ : List Bool := [true,false,false,true]
def binaryZ₁ : List Bool := [false,true,false,true]
def binaryY : List Bool := [false,true,true,false]

theorem binary_run_words :
    bitRuns binaryZ = [2,1,1,2] ∧ bitRuns binaryZ₁ = [1,2,1,2] ∧
    bitRuns binaryY = [1,2,2,1] := by decide

theorem binary_prefix_discrepancies :
    [prefixDelta 0 binaryZ binaryY 1, prefixDelta 0 binaryZ binaryY 2,
     prefixDelta 0 binaryZ binaryY 3, prefixDelta 0 binaryZ binaryY 4] =
      [1,0,-1,0] := by decide

theorem binary_prefix_areas :
    swapDistance binaryZ binaryY = 2 ∧ swapDistance binaryZ₁ binaryY = 1 ∧
    swapDistance binaryY binaryY = 0 := by decide

def binary_two_exchanges : Swaps binaryZ binaryY 2 := by
  have h₁ : Swaps binaryZ binaryZ₁ 1 :=
    Swaps.step (pre := []) (post := [false,true]) false Swaps.nil
  exact Swaps.step (pre := [false,true]) (post := []) true h₁

theorem binary_endpoints :
    (bitRuns binaryZ).length = 4 ∧ (bitRuns binaryZ).sum = 6 ∧
    (bitRuns binaryZ₁).length = 4 ∧ (bitRuns binaryZ₁).sum = 6 ∧
    (bitRuns binaryY).length = 4 ∧ (bitRuns binaryY).sum = 6 := by decide

end KroneckerManuscriptCurrentExamples
