import KroneckerAlgebraic.ColoredPathCounting

/-! Vertical runs for Lemma 4.13 and Propositions 4.15–4.16 of
`kronecker-algebraic.tex`. The executor and its guard are those of
KroneckerStack in the continuity package. We keep the colors in the lists. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Supplement
open KroneckerStack

variable {m : ℕ}

abbrev Word (m : ℕ) := List (ColoredEdge m)
def dirs (w : Word m) := w.map fun e => e.edge.isHorizontal
def run (w : Word m) := execute (w.map ColoredEdge.edge)

/-- Zero debt removes the node, including when its initial grade was zero. -/
def push (g : ℕ) (base : ℤ) (outer : List Node) : List Node :=
  if g = 0 then outer else ⟨g, base⟩ :: outer

/-- A north edge of grade zero has only one color. -/
def blank (m : ℕ) : ColoredEdge m :=
  ⟨.V 0, Nat.zero_le _, ⟨0, by simp [Edge.grade]⟩⟩

@[simp] theorem blank_edge : (blank m).edge = .V 0 := rfl

theorem blank_unique (e : ColoredEdge m) (h : e.edge = .V 0) : e = blank m := by
  rcases e with ⟨e, he, c⟩
  change e = .V 0 at h
  subst e
  have hc : c.val < 1 := by simpa [Edge.grade] using c.isLt
  have hz : c = ⟨0, by simp [Edge.grade]⟩ := Fin.ext (by dsimp; omega)
  rw [hz]
  rfl

@[simp] theorem dirs_nil : dirs ([] : Word m) = [] := rfl
@[simp] theorem dirs_cons (e : ColoredEdge m) (w : Word m) :
    dirs (e :: w) = e.edge.isHorizontal :: dirs w := rfl
@[simp] theorem dirs_append (u v : Word m) : dirs (u ++ v) = dirs u ++ dirs v :=
  List.map_append
@[simp] theorem dirs_blanks (n : ℕ) :
    dirs (List.replicate n (blank m)) = List.replicate n false := by
  simp [dirs, Edge.isHorizontal]
@[simp] theorem dirs_length (w : Word m) : (dirs w).length = w.length := by simp [dirs]

theorem run_nil (s : State) : run ([] : Word m) s = some s := rfl
theorem run_cons (e : ColoredEdge m) (w : Word m) (s : State) :
    run (e :: w) s = (step s e.edge).bind (run w) := rfl

theorem closed_tail {w : Word m} {b : ℤ} {t : State}
    (h : run w ⟨b, []⟩ = some t) : w = [] ∧ t = ⟨b, []⟩ := by
  cases w with
  | nil => simpa [run_nil, eq_comm] using h
  | cons e w => simp [run_cons, step] at h

/-- At the baseline each of the next n vertical edges must have grade
zero. The result also records the unprocessed suffix with every color. -/
theorem strip_vertical {n g : ℕ} {base : ℤ} {outer : List Node} {w : Word m}
    {rest : List Bool} {t : State}
    (hs : dirs w = List.replicate n false ++ rest)
    (h : run w ⟨base, push (g+n) base outer⟩ = some t) :
    ∃ v : Word m, w = List.replicate n (blank m) ++ v ∧ dirs v = rest ∧
      run v ⟨base, push g base outer⟩ = some t := by
  induction n generalizing w with
  | zero => exact ⟨w, rfl, by simpa using hs, h⟩
  | succ n ih =>
    cases w with
    | nil => simp [List.replicate_succ] at hs
    | cons e w =>
      simp only [dirs_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hs
      obtain ⟨k, hk⟩ : ∃ k, e.edge = .V k := by
        cases he : e.edge with
        | H a => simp [he, Edge.isHorizontal] at hs
        | V k => exact ⟨_, rfl⟩
      rw [run_cons, hk, ← Nat.add_assoc] at h
      have hstep : step ⟨base, push (g+n+1) base outer⟩ (.V k) =
          if k = 0 then some ⟨base, push (g+n) base outer⟩ else none := by
        by_cases h0 : k = 0
        · subst k
          simp [step, push]
        · have hb : ¬ base ≤ base - (k : ℤ) := by omega
          simp [step, push, hb, h0]
      rw [hstep] at h
      split at h
      next h0 =>
        subst k
        obtain ⟨v, hv, hd, ht⟩ := ih hs.2 h
        exact ⟨v, by rw [blank_unique e hk, hv, List.replicate_succ]; rfl, hd, ht⟩
      next => contradiction

/-- Execution of a prescribed zero-grade block, including partial payment. -/
theorem run_blanks (n g : ℕ) (b base : ℤ) (outer : List Node) (v : Word m) (hb : base ≤ b) :
    run (List.replicate n (blank m) ++ v) ⟨b, push (g+n) base outer⟩ =
      run v ⟨b, push g base outer⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, run_cons, blank_edge, ← Nat.add_assoc]
    have hs : step ⟨b, push (g+n+1) base outer⟩ (.V 0) =
        some ⟨b, push (g+n) base outer⟩ := by simp [step, push, hb]
    rw [hs, Option.bind_some, ih]

end KroneckerAlgebraic.Supplement
