import KroneckerMechanicalWords
import KroneckerPaperPaths
import Mathlib.Tactic

/-!
# The two explicit edits near sqrt(2)

Example 6.1 (`ex:irrational-two-run-edits`, p. 86).
The floors use real arithmetic. The edits use the manuscript's geometric
insertion and deletion, with zero-based Lean edge index 19 for paper edge 20.
-/
set_option autoImplicit false
namespace KroneckerExampleIrrationalEdits
open KroneckerMechanicalWords KroneckerMechanicalRuns KroneckerPaperPaths
open KroneckerWordCounts

theorem sqrt_prefix (i : Fin 9) :
    ⌊(i.val : ℝ) * Real.sqrt 2⌋ = (![0,1,2,4,5,7,8,9,11] : Fin 9 → ℤ) i := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  have hlo : (7 : ℝ)/5 ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < (10 : ℝ)/7 := by nlinarith
  fin_cases i <;> norm_num [Int.floor_eq_iff]
  all_goals (try constructor) <;> nlinarith

theorem rational_prefix (i : Fin 9) :
    ⌊(i.val : ℝ) * (10/7)⌋ = (![0,1,2,4,5,7,8,10,11] : Fin 9 → ℤ) i := by
  fin_cases i <;> norm_num

def alpha : List ℕ := [1,1,2,1,2,1,1,2]
def beta : List ℕ := [1,1,2,1,2,1,2,1]
def alpha' : List ℕ := [1,1,2,1,2,1,2,2]

theorem sqrt_runs : mechanicalWord (Real.sqrt 2) 0 0 8 = alpha := by
  change List.ofFn (fun i : Fin 8 => natRun (Real.sqrt 2) 0 (0+i.val)) =
    List.ofFn (fun i : Fin 8 => (![1,1,2,1,2,1,1,2] : Fin 8 → ℕ) i)
  congr 1
  funext i
  have hp := sqrt_prefix ⟨i.val, by omega⟩
  have hq := sqrt_prefix ⟨i.val+1, by omega⟩
  simp only [natRun, mechanicalRun, mechanicalPrefix, zero_add]
  rw [hq,hp]
  fin_cases i <;> decide

theorem rational_runs : mechanicalWord (10/7) 0 0 8 = beta := by
  norm_num [mechanicalWord,natRun,mechanicalRun,mechanicalPrefix,beta]

/-- Example 6.1. The sum of absolute differences of the two prefix lists is two. -/
theorem edit_count : (alpha.zipWith (fun a b => Int.natAbs ((a : ℤ)-b)) beta).sum = 2 := by
  decide

theorem legal_lengths :
    (∀ a ∈ alpha, a ∈ Finset.Icc 1 2) ∧
    (∀ a ∈ alpha', a ∈ Finset.Icc 1 2) ∧
    (∀ a ∈ beta, a ∈ Finset.Icc 1 2) := by decide

def X : TNEPath := ofSteps (runWord alpha) 0
def X' : TNEPath := ofSteps (runWord alpha') 0
def Y : TNEPath := ofSteps (runWord beta) 0

theorem insertion : insert X 16 (ofSteps [false] 0) = X' := by
  apply TNEPath.ext <;> rfl

def twentiethEdge : Edge X' := ⟨19, by decide⟩

theorem twentieth_vertical : X'.steps.get twentiethEdge = false := by decide

theorem twentieth_endpoints : edge X' twentiethEdge = ((8,11),(8,12)) := by decide

theorem eighth_run :
    subpath X' 17 20 = translate (simpleRun 2 (by decide)) (7,10) := by
  apply TNEPath.ext <;> rfl

theorem deletion : deleteVertical X' twentiethEdge twentieth_vertical = Y := by
  apply TNEPath.ext <;> rfl

/-- Example 6.1. The endpoints of the two paths in the run-edit example. -/
theorem endpoints :
    vertex X X.steps.length = (8,11) ∧
    vertex X' X'.steps.length = (8,12) ∧
    vertex Y Y.steps.length = (8,11) := by decide

theorem edit_breakdown :
    4 - 2 = 2 ∧ alpha.length = 8 ∧ beta.length = 8 ∧
    alpha.zipWith (fun a b => Int.natAbs ((a : ℤ)-b)) beta = [0,0,0,0,0,0,1,1] ∧
    |(1 : ℤ)-2| + |(2 : ℤ)-1| = 2 := by
  refine ⟨rfl,rfl,rfl,by decide,by norm_num⟩

set_option maxHeartbeats 800000 in
/-- Abscissa i and the corresponding ordinate after the first i runs in each panel. -/
theorem panel_vertices (i : Fin 9) :
    vertex X ((![0,2,4,7,9,12,14,16,19] : Fin 9 → ℕ) i) =
      ((i.val : ℤ),⌊(i.val : ℝ)*Real.sqrt 2⌋) ∧
    vertex X' ((![0,2,4,7,9,12,14,17,20] : Fin 9 → ℕ) i) =
      ((i.val : ℤ),(![0,1,2,4,5,7,8,10,12] : Fin 9 → ℤ) i) ∧
    vertex Y ((![0,2,4,7,9,12,14,17,19] : Fin 9 → ℕ) i) =
      ((i.val : ℤ),⌊(i.val : ℝ)*(10/7)⌋) := by
  rw [sqrt_prefix i,rational_prefix i]
  fin_cases i <;> decide

theorem edited_run_table :
    alpha' = [1,1,2,1,2,1,2,2] ∧ X'.steps = runWord alpha' ∧
    twentiethEdge.val + 1 = 20 ∧ vertex X 16 = (7,9) ∧ vertex X' 17 = (7,10) := by
  decide

end KroneckerExampleIrrationalEdits
