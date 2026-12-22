import KroneckerAlgebraic.CycleWalks
import KroneckerAlgebraic.CycleSystem
import KroneckerPaperPredecessor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Finite examples from §§2–4, with executable enumeration in `ExampleCounts`. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace KroneckerAlgebraic.Examples
open KroneckerStack

/-- Examples 2.21 and 2.30: cycle positions, the lifted subpath, and its endpoint. -/
theorem cycle_five :
    ((List.finRange 5).filter ENENN).map (fun i => i.val + 1) = [1,3] ∧
    ((List.finRange 5).filter fun i => !(ENENN i)).map (fun i => i.val + 1) = [2,4,5] ∧
    (cycleAdvance (0 : Fin 5) 7).val = 2 ∧
    (List.ofFn fun i : Fin 5 => (cycleAdvance (3 : Fin 5) i.val).val) = [3,4,0,1,2] ∧
    cycleShape ENENN (3 : Fin 5) 4 = [false,false,true,false] ∧
    ((cycleShape ENENN (0 : Fin 5) 3).count true,
      (cycleShape ENENN (0 : Fin 5) 3).count false) = (2,1) ∧
    (7 + 4) / 5 = 2 := by decide

/-- Example 2.38 (pp. 22–23). The three root debts and their binomial color counts. -/
theorem root_debt :
    execute [.V 0] ⟨1, [⟨1,1⟩]⟩ = some ⟨1, []⟩ ∧
    execute [.V 0] ⟨1, [⟨2,1⟩]⟩ = some ⟨1, [⟨1,1⟩]⟩ ∧
    execute [.V 0] ⟨1, [⟨3,1⟩]⟩ = some ⟨1, [⟨2,1⟩]⟩ ∧
    [Nat.choose 3 1 * Nat.choose 3 0, Nat.choose 3 2 * Nat.choose 3 0,
      Nat.choose 3 3 * Nat.choose 3 0] = [3,3,1] := by decide

/-- Example 2.43: the horizontal arrow and the stated one-based color. -/
theorem single_edge : cycleMatrix ENENN true 2 3 = 1 ∧
    cycleShape ENENN (2 : Fin 5) 1 = [true] ∧
    ((cycleShape ENENN (0 : Fin 5) 2).count true,
      (cycleShape ENENN (0 : Fin 5) 2).count false) = (1,1) ∧
    3 ≤ Nat.choose 3 2 := by decide

def nodeWord : KroneckerPredecessor.Word 5 := ![.H 2, .V 0, .H 1, .V 0, .V 0]
def nodePrecursor : Fin 5 → Fin 5 := ![0,0,0,2,0]

/-- Example 3.16 (pp. 42–44). The precursor indices satisfy the greedy criterion.
At vertical indices 1, 3, 4 the values 0, 2, 0 give manuscript indices 1, 3, 1. -/
theorem node_precursors : KroneckerPredecessor.ValidThrough nodeWord nodePrecursor 5 := by
  have hu : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
  simp [KroneckerPredecessor.ValidThrough, KroneckerPredecessor.load,
    KroneckerPredecessor.prefixEdges, KroneckerPredecessor.IsHorizontal,
    nodeWord, nodePrecursor, Fin.forall_fin_succ, Edge.grade, hu]
  norm_num [Finset.filter_insert, Finset.filter_singleton, Fin.lt_def]

/-- Examples 3.16 and 3.38. The child at manuscript index 3 starts at Lean index 2.
Its only vertical occurrence has Lean index 3. The other conjuncts check the
prefix debt, surplus, colors, concatenation and cuts. -/
theorem node_extension :
    accept 3 [.H 2,.V 0,.H 1,.V 0,.V 0] = some 1 ∧
    execute [.V 0,.H 1,.V 0] ⟨1,[⟨2,1⟩]⟩ = some ⟨2,[⟨1,1⟩]⟩ ∧
    accept 3 [.H 1,.V 0] = some 0 ∧
    (((List.finRange 5).filter fun i =>
      (nodeWord i).isHorizontal == false && nodePrecursor i == (2 : Fin 5)).map Fin.val) = [3] ∧
    2 ≤ Nat.choose 3 2 ∧ 1 ≤ Nat.choose 3 0 ∧ 3 ≤ Nat.choose 3 1 ∧
    ([.H 2,.V 0,.H 1,.V 0,.V 0] : List Edge) =
      [.H 2] ++ [.V 0] ++ [.H 1,.V 0] ++ [.V 0] ∧
    [1, 1+1, 1+1+2, 1+1+2+1] = ([1,2,4,5] : List ℕ) := by decide

def colorWeight (es : List Edge) : ℕ := (es.map fun e => Nat.choose 3 e.grade).prod

/-- Example 4.17 (pp. 88–89). The five grading tuples have surplus zero and weights
3, 9, 27, 3, 9 in manuscript order. The executable audit in `ExampleCounts`
enumerates the bounded gradings separately. -/
theorem alternating_gradings :
    accept 3 [.H 1,.V 0] = some 0 ∧
    accept 3 [.H 2,.V 0,.H 0,.V 1] = some 0 ∧
    accept 3 [.H 2,.V 0,.H 1,.V 0,.H 0,.V 2] = some 0 ∧
    accept 3 [.H 3,.V 0,.H 0,.V 0,.H 0,.V 2] = some 0 ∧
    accept 3 [.H 3,.V 0,.H 0,.V 1,.H 0,.V 1] = some 0 ∧
    [colorWeight [.H 1,.V 0], colorWeight [.H 2,.V 0,.H 0,.V 1],
      colorWeight [.H 2,.V 0,.H 1,.V 0,.H 0,.V 2],
      colorWeight [.H 3,.V 0,.H 0,.V 0,.H 0,.V 2],
      colorWeight [.H 3,.V 0,.H 0,.V 1,.H 0,.V 1]] = [3,9,27,3,9] := by decide

/-- Example 2.18 (pp. 11–12). The three displayed gradings are accepted and have weights 27, 3, 3.
Exhaustiveness is checked separately by the finite executable audit. -/
-- The words follow the row order of the grading table in Example 2.18.
theorem rational_gradings :
    accept 3 [.H 2,.V 0,.H 1,.V 0,.V 1] = some 0 ∧
    accept 3 [.H 3,.V 0,.H 0,.V 0,.V 1] = some 0 ∧
    accept 3 [.H 3,.V 0,.H 0,.V 1,.V 0] = some 0 ∧
    [colorWeight [.H 2,.V 0,.H 1,.V 0,.V 1],
      colorWeight [.H 3,.V 0,.H 0,.V 0,.V 1],
      colorWeight [.H 3,.V 0,.H 0,.V 1,.V 0]] = [27,3,3] ∧
    27 + 3 + 3 = (33 : ℕ) := by decide

/-- Example 8.3. Coefficient lengths and binomial coefficients.
The executable audit compares coefficients in increasing edge length. -/
theorem coefficient_lengths :
    (List.range 7).map (fun n => 5 * (n+1)) = [5,10,15,20,25,30,35] ∧
    (List.range 5).map (Nat.choose 3) = [1,3,3,1,0] := by decide

end KroneckerAlgebraic.Examples
