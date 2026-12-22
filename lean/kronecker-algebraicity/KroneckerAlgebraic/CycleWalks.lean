import KroneckerAlgebraic.CycleCounting
/-! Orientations and endpoints of walks on the cycle in §2 and their use in Lemma 4.10. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerStack

/-- Definition 2.20(1). The vertex reached after a prescribed number of cycle edges. -/
def cycleAdvance {L : ℕ} (a : Fin L) (n : ℕ) : Fin L :=
  ⟨(a.val + n) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

@[simp] theorem cycleAdvance_zero {L : ℕ} (a : Fin L) : cycleAdvance a 0 = a := by
  apply Fin.ext
  simp [cycleAdvance, Nat.mod_eq_of_lt a.isLt]

theorem cycleAdvance_succ {L : ℕ} (a : Fin L) (n : ℕ) :
    cycleAdvance a (n + 1) = cycleAdvance (cycleNext a) n := by
  apply Fin.ext
  simp [cycleAdvance, cycleNext, Nat.add_mod, Nat.add_left_comm,
    Nat.add_comm]

/-- Definition 2.26. The orientation list read from a fixed cycle vertex. -/
def cycleShape {L : ℕ} (W : Fin L → Bool) (a : Fin L) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => W (cycleAdvance a i.val)

/-- Lemma 2.27, Claim 1, for the orientation word of the realized subpath. -/
@[simp] theorem cycleShape_length {L : ℕ} (W : Fin L → Bool) (a : Fin L) (n : ℕ) :
    (cycleShape W a n).length = n := by simp [cycleShape]

@[simp] theorem cycleShape_zero {L : ℕ} (W : Fin L → Bool) (a : Fin L) :
    cycleShape W a 0 = [] := rfl

theorem cycleShape_succ {L : ℕ} (W : Fin L → Bool) (a : Fin L) (n : ℕ) :
    cycleShape W a (n + 1) = W a :: cycleShape W (cycleNext a) n := by
  -- Unfold the fold directly to avoid the list extensionality proof in List.ofFn_succ.
  simp only [cycleShape, List.ofFn, Fin.foldr_succ, Fin.val_zero, Fin.val_succ,
    cycleAdvance_zero, cycleAdvance_succ]

/-- Lemma 2.29. A walk has exactly its prescribed orientations and endpoint. -/
theorem walk_iff_shape {m L : ℕ} (W : Fin L → Bool) (a b : Fin L)
    (w : List (ColoredEdge m)) :
    Walk W a b w ↔
      w.map (fun e => e.edge.isHorizontal) = cycleShape W a w.length ∧
      cycleAdvance a w.length = b := by
  induction w generalizing a with
  | nil => simp
  | cons e w ih =>
    simp only [Walk, follow, List.length_cons, List.map_cons, cycleShape_succ,
      List.cons.injEq, cycleAdvance_succ]
    by_cases he : W a = e.edge.isHorizontal
    · simp only [he, ↓reduceIte]
      simpa only [Walk, true_and] using ih (cycleNext a)
    · simp [he, Ne.symm he]

/-- A closed walk at vertex zero has length divisible by the cycle length. -/
theorem walk_zero_dvd {m L : ℕ} (hL : 0 < L) (W : Fin L → Bool)
    {w : List (ColoredEdge m)} (hw : Walk W ⟨0, hL⟩ ⟨0, hL⟩ w) :
    L ∣ w.length := by
  have h := congrArg Fin.val ((walk_iff_shape W _ _ w).mp hw).2
  exact Nat.dvd_of_mod_eq_zero (by simpa [cycleAdvance] using h)

theorem cycleAdvance_add {L : ℕ} (a : Fin L) (n k : ℕ) :
    cycleAdvance a (n + k) = cycleAdvance (cycleAdvance a n) k := by
  apply Fin.ext
  simp [cycleAdvance, Nat.add_assoc]

theorem cycleShape_add {L : ℕ} (W : Fin L → Bool) (a : Fin L) (n k : ℕ) :
    cycleShape W a (n + k) =
      cycleShape W a n ++ cycleShape W (cycleAdvance a n) k := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, cycleShape_succ, ih, cycleShape_succ, cycleAdvance_succ,
      List.cons_append]

/-- A literal nonempty orientation list labels a cycle. -/
def listCycle (U : List Bool) : Fin U.length → Bool := fun i => U[i.val]'i.isLt

private theorem ofFn_listCycle (U : List Bool) : List.ofFn (listCycle U) = U := by
  induction U with
  | nil => rfl
  | cons b U ih =>
    change List.ofFn (n := U.length + 1) (listCycle (b :: U)) = _
    rw [List.ofFn, Fin.foldr_succ]
    exact congrArg (List.cons b) ih

theorem cycleShape_one_turn (U : List Bool) (hU : 0 < U.length) :
    cycleShape (listCycle U) ⟨0, hU⟩ U.length = U := by
  unfold cycleShape
  refine Eq.trans ?_ (ofFn_listCycle U)
  apply congrArg List.ofFn
  funext i
  apply congrArg (listCycle U)
  exact Fin.ext (by simp [cycleAdvance, Nat.mod_eq_of_lt i.isLt])

@[simp] theorem cycleAdvance_turns {L : ℕ} (hL : 0 < L) (n : ℕ) :
    cycleAdvance ⟨0, hL⟩ (L * n) = ⟨0, hL⟩ := by
  apply Fin.ext
  simp [cycleAdvance]

theorem walk_zero_iff {m : ℕ} (U : List Bool) (hU : 0 < U.length)
    (w : List (ColoredEdge m)) :
    Walk (listCycle U) ⟨0, hU⟩ ⟨0, hU⟩ w ↔
      w.map (fun e => e.edge.isHorizontal) = cycleShape (listCycle U) ⟨0, hU⟩ w.length ∧
      U.length ∣ w.length := by
  rw [walk_iff_shape]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact Nat.dvd_of_mod_eq_zero (by simpa [cycleAdvance] using congrArg Fin.val h)
  · intro h
    apply Fin.ext
    simpa [cycleAdvance] using Nat.mod_eq_zero_of_dvd h

end KroneckerAlgebraic
