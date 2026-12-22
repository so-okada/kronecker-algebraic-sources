import KroneckerGeometricPrograms

/-!
# Run-edits and their ordered lists

Each individual operation has a run as its source; its target need not be a run.
A run-edit list requires every recorded target to be a run. The identity is the
empty list. The length and counts retain the order of the operations.

PDF references:
- Definition 4.1 (`sync:surgery:2`, p. 52)
- Proposition 4.10 (`prop:composition`, p. 66)
-/
set_option autoImplicit false
noncomputable section
namespace KroneckerPaperPaths

/-- Definition 2.2 (`def:word`, p. 3), part (4). A nonempty list of simple runs. -/
def IsRun (U : TNEPath) : Prop :=
  ∃ rs : List ℕ, rs ≠ [] ∧ (∀ r ∈ rs, 0 < r) ∧ U = runPath rs U.origin

/-- Definition 4.1. Run-edits and their lists. -/
inductive RunEdit : TNEPath → TNEPath → Type
  | north (U : TNEPath) (hU : IsRun U) (i : ℕ) (hi : i ≤ U.steps.length) :
      RunEdit U (insert U i (ofSteps [false] 0))
  | delete (U : TNEPath) (hU : IsRun U) (v : Edge U)
      (hv : U.steps.get v = false) : RunEdit U (deleteVertical U v hv)
  | complete (U : TNEPath) (hU : IsRun U) (i r : ℕ)
      (hi : i ≤ U.steps.length) (hr : 0 < r) :
      RunEdit U (insert U i (simpleRun r hr))
  | exchange (U : TNEPath) (hU : IsRun U) (A B : List ℕ) (r s : ℕ)
      (h : U = runPath (A ++ [r, s] ++ B) U.origin) :
      RunEdit U (exchangeRuns U A.length)

  /-- Definition 4.1 allows the suffix to start with vertical steps. -/
  | exchangeSegment (U : TNEPath) (hU : IsRun U) (L R : List Bool) (a b : ℕ)
      (ha : 0 < a) (hb : 0 < b)
      (h : U.steps = L ++ (simpleRun a ha).steps ++ (simpleRun b hb).steps ++ R) :
      RunEdit U (ofSteps (L ++ (simpleRun b hb).steps ++ (simpleRun a ha).steps ++ R) U.origin)

/-- An initial string of k north steps in the suffix stays after the exchanged pair. -/
def RunEdit.exchangeWithTail (U : TNEPath) (hU : IsRun U) (L R : List Bool)
    (a b k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : U.steps = L ++ (simpleRun a ha).steps ++ (simpleRun (b+k) (by omega)).steps ++ R) :
    RunEdit U (ofSteps
      (L ++ (simpleRun b hb).steps ++ (simpleRun (a+k) (by omega)).steps ++ R) U.origin) := by
  have tail (j : ℕ) (hj : 0 < j) :
      (simpleRun (j+k) (by omega)).steps = (simpleRun j hj).steps ++ List.replicate k false := by
    rw [simpleRun_steps, simpleRun_steps, List.replicate_add]
    rfl
  have t := RunEdit.exchangeSegment U hU L (List.replicate k false ++ R) a b ha hb
    (by simpa only [tail b hb, List.append_assoc] using h)
  simpa only [tail a ha, List.append_assoc] using t

/-- Definition 4.1(2) (`sync:surgery:2`, p. 52). A vertical run-edit inserts one north step or
deletes one vertical edge. -/
def RunEdit.IsVertical {U V : TNEPath} : RunEdit U V → Prop
  | .north .. => True
  | .delete .. => True
  | .complete .. => False
  | .exchange .. => False
  | .exchangeSegment .. => False

theorem RunEdit.source_isRun {U V : TNEPath} (t : RunEdit U V) : IsRun U := by
  cases t <;> assumption

/-- Definition 4.1(2) (`sync:surgery:2`, p. 52). A vertical edit changes the
number of steps by one, even when the resulting path is not a run. -/
theorem RunEdit.length_of_vertical {U V : TNEPath} (t : RunEdit U V) (h : t.IsVertical) :
    V.steps.length = U.steps.length + 1 ∨ U.steps.length = V.steps.length + 1 := by
  cases t with
  | north _ i hi =>
    left
    simp only [insert_steps, ofSteps_steps, List.length_append, List.length_take,
      List.length_cons, List.length_nil, List.length_drop]
    omega
  | delete _ v _ =>
    right
    have hv' : v.val < U.steps.length := v.isLt
    simp only [deleteVertical_steps, List.length_append, List.length_take, List.length_drop]
    omega
  | _ => exact False.elim h

/-- Definition 4.1. Run-edits and their lists. -/
inductive RunEditList (U : TNEPath) : TNEPath → ℕ → Type
  | nil (hU : IsRun U) : RunEditList U U 0
  | snoc {V W : TNEPath} {n : ℕ} (ts : RunEditList U V n) (t : RunEdit V W)
      (hW : IsRun W) :
      RunEditList U W (n + 1)

theorem RunEditList.empty_target {U V : TNEPath} (ts : RunEditList U V 0) : V = U := by
  cases ts
  rfl

theorem RunEditList.source_isRun {U V : TNEPath} {n : ℕ}
    (ts : RunEditList U V n) : IsRun U := by
  induction ts with
  | nil h => exact h
  | snoc _ _ _ ih => exact ih

theorem RunEditList.target_isRun {U V : TNEPath} {n : ℕ}
    (ts : RunEditList U V n) : IsRun V := by
  cases ts with
  | nil h => exact h
  | snoc _ _ h => exact h

def RunEditList.append {U V W : TNEPath} {n k : ℕ}
    (ts : RunEditList U V n) (ss : RunEditList V W k) : RunEditList U W (n + k) := by
  induction ss with
  | nil => simpa using ts
  | snoc _ t hW ih => simpa [Nat.add_assoc] using RunEditList.snoc ih t hW

def EditProgram.length {m K A D : ℕ} {U V : TNEPath} :
    EditProgram m U V K A D → ℕ
  | .nil => 0
  | .complete p .. => p.length + 1
  | .north p .. => p.length + 1
  | .delete p .. => p.length + 1

/-- Proposition 4.10, hypothesis (a): the specified counts allow any ordering of the operations. -/
theorem EditProgram.length_eq {m K A D : ℕ} {U V : TNEPath}
    (p : EditProgram m U V K A D) : p.length = K + A + D := by
  induction p with
  | nil => rfl
  | complete p r i hr hi ih => simp only [length, ih]; omega
  | north p i hi ih => simp only [length, ih]; omega
  | delete p k hv ih => simp only [length, ih]; omega

end KroneckerPaperPaths
