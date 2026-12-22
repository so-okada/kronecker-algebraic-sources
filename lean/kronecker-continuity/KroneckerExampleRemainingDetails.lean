import KroneckerManuscriptCurrentExamples
import KroneckerExampleEntropyBound

/-! Additional geometric and numerical assertions in Example 2.36 (`ex:small-frame`, p. 37), Example 3.9 (`ex:shell-preserving-draining`, p. 44),
Example 5.5 (`ex:rational-run-five-thirds`, p. 77), Example 9.16 (`ex:binary-two-exchanges`, p. 187), and Example 10.13 (`ex:upper-bound-four-half`, p. 213). Indices of Lean edges are zero-based. -/
noncomputable section
set_option autoImplicit false
namespace KroneckerExampleRemainingDetails
open KroneckerPaperPaths KroneckerManuscriptCurrentExamples
open KroneckerPredecessor KroneckerStack Matrix

theorem small_frame_geometry :
    vertex (runPath [2,2,1] 0) 6 = (2,4) ∧
    vertex (runPath [2,2,1] 0) 8 = (3,5) ∧ (5/3 : ℝ)*2 < 4 := by
  exact ⟨by decide, by decide, by norm_num⟩

theorem small_frame_euler : KroneckerManuscriptTarget.euler
    (KroneckerScopedCanonicalPublishedEuler.family KroneckerReadableMain.geometry) 3 2 5 = 3 :=
  KroneckerExample25.euler KroneckerReadableMain.geometry
    (Classical.choice (KroneckerFiniteCoefficientIntegration.finite_enumeration
      KroneckerReadableMain.geometry))

def shellWord : Fin 4 → KroneckerStack.Edge := ![.H 2,.V 0,.H 0,.V 0]
def shellPrecursor (_ : Fin 4) : Fin 4 := 0

theorem shell_precursor_valid : ValidThrough shellWord shellPrecursor 4 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  simp [ValidThrough, Fin.forall_fin_succ, shellWord, shellPrecursor,
    IsHorizontal, load, prefixEdges, KroneckerStack.Edge.grade, hu]
  norm_num [Finset.filter_insert, Finset.filter_singleton, Fin.lt_def]

theorem shell_precursor_values (p : Fin 4 → Fin 4)
    (hp : ValidThrough shellWord p 4) : p 1 = 0 ∧ p 3 = 0 := by
  have h := valid_unique shellWord p shellPrecursor hp shell_precursor_valid
  exact ⟨h 1 (by decide) (by decide), h 3 (by decide) (by decide)⟩

theorem shell_node : NodeRun shellInput 1 :=
  KroneckerStack.connected_node shell_input_connected

theorem shell_node_full : IsNode shellWord shellPrecursor 0 3 ∧
    nodeSubword shellWord 0 3 = shellInput := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  constructor
  · constructor
    · trivial
    · intro h; exact h
    · rfl
    · norm_num [load, prefixEdges, shellWord, shellPrecursor, IsHorizontal,
        KroneckerStack.Edge.grade, hu, Finset.filter_insert, Finset.filter_singleton]
    · intro w _ _; exact Nat.le_of_lt_succ w.isLt
  · rfl

theorem shell_edge_balances :
    baseline shellWord 0 = 1 ∧ baseline shellWord 1 = 1 ∧ baseline shellWord 3 = 2 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  norm_num [baseline, balance, shellWord, credit, prefixEdges, hu,
    Finset.filter_insert, Finset.filter_singleton, Fin.lt_def, KroneckerStack.Edge.credit]

theorem shell_geometry :
    runPath [1,1] 0 = power (simpleRun 1 (by decide)) 2 ∧
    runPath [1,1,1,1] 0 = power (simpleRun 1 (by decide)) 4 := by
  constructor <;> apply TNEPath.ext <;> rfl

theorem rational_slope_range (m : ℕ) (hm : 3 ≤ m) :
    (1 : ℝ) < 5/3 ∧ (5/3 : ℝ) < KroneckerCurrentMechanicalNotation.Mrun m := by
  constructor
  · norm_num
  · unfold KroneckerCurrentMechanicalNotation.Mrun
    split_ifs with h
    · norm_num
    · have hn : 2 ≤ m-2 := by omega
      have hr : (2 : ℝ) ≤ (m-2 : ℕ) := by exact_mod_cast hn
      linarith

theorem rational_rotations :
    rotateRuns (runPath [1,2,2] 0) 2 = runPath [2,1,2] 0 ∧
    rotateRuns (runPath [1,2,2] 0) 1 = runPath [2,2,1] 0 := by
  constructor <;> apply TNEPath.ext <;> rfl

theorem rational_endpoints :
    vertex (runPath [1,2,2] 0) 8 = (3,5) ∧
    vertex (runPath [2,1,2] 0) 8 = (3,5) ∧
    vertex (runPath [2,2,1] 0) 8 = (3,5) := by decide

/-- Example 9.16. The two exchanges on the four-run path. -/
theorem binary_geometric_exchanges :
    exchangeRuns (runPath [2,1,1,2] 0) 0 = runPath [1,2,1,2] 0 ∧
    exchangeRuns (runPath [1,2,1,2] 0) 2 = runPath [1,2,2,1] 0 ∧
    (runPath [1,2] 0).steps.length = 5 ∧
    (runPath [2,1,1,2] 0).steps.length = 10 := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> apply TNEPath.ext <;> rfl

open KroneckerEndpointRoots KroneckerRootCrossRatio KroneckerReductionIndexHelpers
open KroneckerExampleEntropyBound KroneckerReductionWordHelpers

theorem exchange_flag_and_slope :
    (if (1/2 : ℝ) < 1 then 1 else 0 : ℕ) = 1 ∧
    KroneckerRealFundamentalRepresentative.orient (1/2) = 2 := by
  norm_num [KroneckerRealFundamentalRepresentative.orient]

theorem endpoint_ratio : ratio 4 2 = 1 := by
  unfold ratio
  rw [roots.1, roots.2]
  have h : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
  ring

theorem iteration_threshold : threshold 4 2 = -1/2 := by
  unfold threshold
  rw [endpoint_ratio, Real.log_div (by norm_num) (ne_of_gt (upperRoot_positive (by norm_num))),
    Real.log_one]
  have h : Real.log (upperRoot 4) ≠ 0 :=
    ne_of_gt (Real.log_pos (one_lt_upperRoot (by norm_num)))
  field_simp
  ring

theorem iteration_count : stoppingIndex 4 2 = 0 := by
  norm_num [stoppingIndex, iteration_threshold]

theorem iteration_slope_and_reflection_flag :
    KroneckerRealReflectionIterates.orbit 4 2 (stoppingIndex 4 2) = 2 ∧
    (if (4 : ℝ)/2 < 2 then 1 else 0 : ℕ) = 0 := by
  norm_num [iteration_count, KroneckerRealReflectionIterates.orbit]

theorem slope_matrix : wordMat (4 : ℝ) (specified 4 (1/2)) = !![0,1;1,0] := by
  rw [specified_word]
  simp [wordMat, stepMat]

theorem matrix_action :
    wordMat (4 : ℝ) (specified 4 (1/2)) *ᵥ ![1,1/2] = ![1/2,1] ∧
    (1/2 : ℝ) • (![1,2] : Fin 2 → ℝ) = ![1/2,1] := by
  rw [slope_matrix]
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Heights in the three panels at each integer abscissa, starting at the origin. -/
theorem rational_floor_table (i : Fin 4) :
    ⌊(5 : ℝ)*i.val/3⌋ = (![0,1,3,5] : Fin 4 → ℤ) i ∧
    ⌊1/3 + (5 : ℝ)*i.val/3⌋ = (![0,2,3,5] : Fin 4 → ℤ) i ∧
    ⌊2/3 + (5 : ℝ)*i.val/3⌋ = (![0,2,4,5] : Fin 4 → ℤ) i := by
  fin_cases i <;> norm_num

theorem rational_figure_vertices (i : Fin 4) :
    vertex (runPath [1,2,2] 0) ((![0,2,5,8] : Fin 4 → ℕ) i) =
      ((i.val : ℤ),⌊(5 : ℝ)*i.val/3⌋) ∧
    vertex (runPath [2,1,2] 0) ((![0,3,5,8] : Fin 4 → ℕ) i) =
      ((i.val : ℤ),⌊1/3 + (5 : ℝ)*i.val/3⌋) ∧
    vertex (runPath [2,2,1] 0) ((![0,3,6,8] : Fin 4 → ℕ) i) =
      ((i.val : ℤ),⌊2/3 + (5 : ℝ)*i.val/3⌋) := by
  rw [(rational_floor_table i).1,(rational_floor_table i).2.1,(rational_floor_table i).2.2]
  fin_cases i <;> decide

open KroneckerBinarySwapRuns in
theorem binary_lengths :
    (bitRuns binaryZ).count 2 = 2 ∧ (bitRuns binaryY).count 2 = 2 ∧
    (runPath [1] 0).steps.length = 2 ∧ (runPath [2] 0).steps.length = 3 ∧
    (runPath [1,2] 0).steps.length = 2 + 3 ∧ 2 + 3 = 5 := by decide

open KroneckerBinarySwapRuns KroneckerBinaryPrefixArea in
theorem binary_figure_labels :
    [binaryZ,binaryZ₁,binaryY].map (fun w => swapDistance w binaryY) = [2,1,0] ∧
    [binaryZ,binaryZ₁,binaryY].map (fun w => vertex (runPath (bitRuns w) 0) 10) =
      [(4,6),(4,6),(4,6)] := by decide

/-- The logarithm, ceiling and maximum in the printed iteration count. -/
theorem iteration_arithmetic :
    (1/2 : ℝ) < 1 ∧ (1/2 : ℝ)⁻¹ = 2 ∧ 1 < 2 + Real.sqrt 3 ∧
    (2-(2-Real.sqrt 3))/((2+Real.sqrt 3)-2) = 1 ∧
    Real.log (1/(2+Real.sqrt 3)) / (2*Real.log (2+Real.sqrt 3)) = -1/2 ∧
    (⌈(-1/2 : ℝ)⌉ : ℤ) = 0 ∧ max (0 : ℤ) ⌈(-1/2 : ℝ)⌉ = 0 ∧ (4 : ℝ)/2 = 2 := by
  have hr := endpoint_ratio
  unfold ratio at hr
  rw [roots.1,roots.2] at hr
  have ht := iteration_threshold
  unfold threshold at ht
  rw [endpoint_ratio,roots.2] at ht
  have hu : 1 < upperRoot 4 := one_lt_upperRoot (by norm_num)
  rw [roots.2] at hu
  exact ⟨by norm_num,by norm_num,hu,hr,ht,by norm_num,by norm_num,by norm_num⟩

theorem matrix_powers :
    wordMat (4 : ℝ) (specified 4 (1/2)) =
      stepMat (4 : ℝ) .central ^ (0 : ℕ) *
      (stepMat (4 : ℝ) .swap * stepMat (4 : ℝ) .central) ^ (0 : ℕ) *
      stepMat (4 : ℝ) .swap ^ (1 : ℕ) ∧
    scale 4 (specified 4 (1/2)) (1/2) = 0 + 1 * (1/2 : ℝ) := by
  rw [slope_matrix,scale_value]
  simp [stepMat]

/-- The manuscript index is i+1. This identity holds for every real intercept. -/
theorem rational_difference (u : ℝ) (i : ℕ) :
    KroneckerMechanicalRuns.mechanicalRun (5/3) u i =
      ⌊u + 5*((i : ℝ)+1)/3⌋ - ⌊u + 5*(i : ℝ)/3⌋ := by
  unfold KroneckerMechanicalRuns.mechanicalRun KroneckerMechanicalRuns.mechanicalPrefix
  rw [Nat.cast_add,Nat.cast_one,show ((i : ℝ)+1)*(5/3) = 5*((i : ℝ)+1)/3 by ring,
    show (i : ℝ)*(5/3) = 5*(i : ℝ)/3 by ring]

end KroneckerExampleRemainingDetails
