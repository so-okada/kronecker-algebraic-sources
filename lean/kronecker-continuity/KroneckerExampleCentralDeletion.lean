import KroneckerManuscriptProofDetails
import KroneckerGeometricCounts
import KroneckerReadableMain

/-! Concrete Lean proofs for Example 8.4 (`ex:central-one-deletion`, p. 169).
The seventh edge has zero-based index 6. The proof of `adjacent_value` specializes
the first identity of Weist [22, Theorem 6.6] to `m = 3` and `d = 15`. -/
noncomputable section
set_option autoImplicit false
namespace KroneckerExampleCentralDeletion
open KroneckerPaperPaths KroneckerPaperPathGradings KroneckerWordCounts
open KroneckerFrameBadDensity KroneckerFrameSlope KroneckerMechanicalWords
open KroneckerMechanicalRuns KroneckerReadableMain

def parameters : KroneckerFrameIdentity.Parameters where
  m := 3
  a := 5
  b := 7
  d₁ := 8
  d₂ := 11
  k := 6
  hm := by decide
  ha := by decide
  hab := by decide
  coprime := by decide
  hd₁ := by decide
  hd₂ := by decide
  determinant := by norm_num
  length_eq := rfl

theorem frame_parameters : 7*3 % 5 = 1 ∧ parameters.d₁ = 8 ∧
    parameters.d₂ = 11 ∧ frameSlope 5 7 8 = (11/8 : ℝ) := by
  norm_num [parameters, frameSlope]

theorem floor_table (i : Fin 6) :
    ⌊(11 : ℝ)*i.val/8⌋ = (![0,1,2,4,5,6] : Fin 6 → ℤ) i := by
  fin_cases i <;> norm_num

def runs : List ℕ := [1,1,2,1,1,1]
def U : TNEPath := runPath runs 0

theorem frame_word : frameWord 5 7 8 = runs := by
  norm_num [frameWord, mechanicalWord, natRun, mechanicalRun, mechanicalPrefix,
    frameSlope, runs]

theorem unique_long_run (i : Fin runs.length) : runs[i.val] = 2 ↔ i.val = 2 := by
  fin_cases i <;> decide

def seventhEdge : Edge U := ⟨6, by decide⟩
theorem seventh_vertical : U.steps.get seventhEdge = false := by decide
theorem seventh_endpoints : edge U seventhEdge = ((3,3),(3,4)) := by decide
theorem third_run : subpath U 4 7 = translate (simpleRun 2 (by decide)) (2,2) := by
  apply TNEPath.ext <;> rfl
theorem deletion : deleteVertical U seventhEdge seventh_vertical =
    power (simpleRun 1 (by decide)) 6 := by
  apply TNEPath.ext <;> rfl

theorem deletion_parameters : runs.length = 6 ∧ runs.count 2 = 1 ∧
    runs.length + 2 + 8*runs.count 2 = 16 ∧
    (runs.length+runs.count 2).choose (runs.count 2)*64^(runs.count 2) = 448 := by
  decide

theorem count_bound : connectedCount 3 U 0 ≤
    448*connectedCount 3 (power (simpleRun 1 (by decide)) 16) 0 := by
  have h := geometric_binary_deletion runs 0 (by decide)
  rw [deletion_parameters.2.2.1, deletion_parameters.2.2.2] at h
  exact h

theorem proposition_hypotheses : Nat.Coprime 5 2 ∧ 2*2 ≤ 5 ∧ 5+8*2-6 = 15 := by
  decide

theorem adjacent_frame : frameWord 15 16 16 = List.replicate 16 1 := by
  norm_num [frameWord, mechanicalWord, natRun, mechanicalRun, mechanicalPrefix, frameSlope]

theorem input_dictionary : (connectedCount 3 U 0 : ℤ) =
    3*KroneckerManuscriptTarget.euler
      (KroneckerScopedCanonicalPublishedEuler.family geometry) 3 5 7 := by
  rw [U, connectedCount_runPath, ← frame_word]
  exact KroneckerScopedActualFrameApplication.literal_identity geometry counting parameters

theorem target_dictionary :
    (connectedCount 3 (power (simpleRun 1 (by decide)) 16) 0 : ℝ) =
      3*KroneckerScopedWeistCentralLowerLimit.E geometry 15 1 := by
  have he : power (simpleRun 1 (by decide)) 16 = runPath (List.replicate 16 1) 0 := by
    apply TNEPath.ext <;> rfl
  rw [he, connectedCount_runPath]
  exact KroneckerScopedDeleteAdjacentEuler.all_one_euler geometry counting 15 (by decide)

theorem euler_bound : KroneckerScopedWeistCentralLowerLimit.E geometry 5 2 ≤
    448*KroneckerScopedWeistCentralLowerLimit.E geometry 15 1 := by
  have h := KroneckerScopedDeleteActualFinite.finite_comparison geometry counting
    5 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [Nat.choose] at h ⊢
  exact h

theorem adjacent_value : KroneckerScopedWeistCentralLowerLimit.E geometry 15 1 =
    (3 : ℝ)/(16*33)*(Nat.choose 66 15 : ℝ) := by
  rw [KroneckerScopedPublishedAdjacent.central_euler_eq,
    KroneckerScopedPublishedAdjacent.adjacent_formula geometry adjacent 3 15
      (by decide) (by decide)]
  change (3 : ℝ)/((15+1)*(2*15+3))*(Nat.choose 66 15 : ℝ) = _
  congr 1
  norm_num

theorem weighted_adjacent_value :
    448*KroneckerScopedWeistCentralLowerLimit.E geometry 15 1 =
      (28/11 : ℝ)*(Nat.choose 66 15 : ℝ) := by
  rw [adjacent_value]
  ring

/-- Example 8.4. The explicit Euler characteristic estimate for the one-deletion example. -/
theorem explicit_euler_bound : KroneckerScopedWeistCentralLowerLimit.E geometry 5 2 ≤
    (28/11 : ℝ)*(Nat.choose 66 15 : ℝ) := by
  calc
    _ ≤ 448*KroneckerScopedWeistCentralLowerLimit.E geometry 15 1 := euler_bound
    _ = _ := weighted_adjacent_value

open KroneckerManuscriptCanonicalFrame in
/-- Compute both canonical frames from the modular inverses in Definition 2.29. -/
theorem canonical_frames :
    FrameWidth 5 7 = 8 ∧ FrameHeight 5 7 = 11 ∧ FrameSlope 5 7 = 11/8 ∧
    FrameRun 5 7 = U ∧ FrameRun 15 16 = power (simpleRun 1 (by decide)) 16 := by
  have hw : FrameWidth 5 7 = 8 := by
    unfold FrameWidth
    rw [← inverseResidue_unique (a:=5) (b:=7) (t:=3) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  have hw' : FrameWidth 15 16 = 16 := by
    unfold FrameWidth
    rw [← inverseResidue_unique (a:=15) (b:=16) (t:=1) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  have hh : FrameHeight 5 7 = 11 := by
    unfold FrameHeight
    rw [hw]
  refine ⟨hw,hh,?_,?_,?_⟩
  · norm_num [FrameSlope,hh,hw]
  · unfold FrameRun
    rw [hw]
    exact congrArg (fun l => runPath l 0) frame_word
  · unfold FrameRun
    rw [hw']
    have h := congrArg (fun l => runPath l 0) adjacent_frame
    exact h.trans (by apply TNEPath.ext <;> rfl)

theorem deletion_figure_labels :
    seventhEdge.val + 1 = 7 ∧ vertex U U.steps.length = (6,7) ∧
    vertex (deleteVertical U seventhEdge seventh_vertical)
      (deleteVertical U seventhEdge seventh_vertical).steps.length = (6,6) := by
  rw [deletion]
  decide

theorem deletion_arithmetic :
    5 + 2 = 7 ∧ 5 + 1 = runs.length ∧ 2 - 1 = runs.count 2 ∧
    2 * 2 = 4 ∧ 6 + 2 + 8 * 1 = 16 ∧ 6 + 1 = 7 ∧
    Nat.choose 7 1 = 7 ∧ Nat.choose 7 1 * 64 = 448 ∧
    15 + 1 = 16 ∧ 2 * 15 + 3 = 33 ∧ 2 * 33 = 66 := by decide

theorem adjacent_multiplier : 448 * ((3 : ℝ)/(16*33)) = 28/11 := by norm_num

end KroneckerExampleCentralDeletion
