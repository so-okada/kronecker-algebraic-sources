import KroneckerAlgebraic.Supplement.Vertical
import KroneckerAlgebraic.PeriodicWordCounting

/-! Proposition 4.16 of `kronecker-algebraic.tex`. The first m north
edges clear the second horizontal edge at baseline 2. The remaining m
clear the first at baseline 1, spending exactly one unit of balance. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Supplement
open KroneckerStack KroneckerWordCounts
variable {m : ℕ}

/-- The orientation word E² N^(2m). -/
def doubleBlock (m : ℕ) : List Bool := true :: true :: List.replicate (2*m) false

private def full (m : ℕ) : ColoredEdge m :=
  ⟨.H m, le_rfl, ⟨0, by simp [Edge.grade]⟩⟩

private theorem full_unique (e : ColoredEdge m) (h : e.edge = .H m) : e = full m := by
  rcases e with ⟨e, he, c⟩
  change e = .H m at h
  subst e
  have hc : c.val < 1 := by simpa [Edge.grade] using c.isLt
  have hz : c = ⟨0, by simp [Edge.grade]⟩ := Fin.ext (by dsimp; omega)
  rw [hz]
  rfl

private def marked (k l : ℕ) (e : Letter m false 1) : Word m :=
  List.replicate k (blank m) ++ e.val :: List.replicate l (blank m)

private theorem marked_inj {k l i j : ℕ} {e f : Letter m false 1}
    (h : marked k l e = marked i j f) : k = i ∧ e = f := by
  have he : e.val.edge = .V 1 := e.property
  have hf : f.val.edge = .V 1 := f.property
  unfold marked at h
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => exact ⟨rfl, Subtype.ext (List.cons.inj h).1⟩
    | succ i =>
      rw [List.replicate_succ (n := i)] at h
      have hh : e.val = blank m := (List.cons.inj h).1
      simp [hh] at he
  | succ k ih =>
    cases i with
    | zero =>
      rw [List.replicate_succ] at h
      have hh : blank m = f.val := (List.cons.inj h).1
      simp [← hh] at hf
    | succ i =>
      rw [List.replicate_succ, List.replicate_succ (n := i)] at h
      obtain ⟨h₁, h₂⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg Nat.succ h₁, h₂⟩

private theorem marked_run (k l : ℕ) (e : Letter m false 1) :
    run (marked k l e) ⟨2, push (k+1+l) 1 []⟩ = some ⟨1, []⟩ := by
  have he : e.val.edge = .V 1 := e.property
  have hs : step ⟨2, push (l+1) 1 []⟩ (.V 1) = some ⟨1, push l 1 []⟩ := by
    simp [step, push]
  rw [marked, show k+1+l = l+1+k by omega, run_blanks _ _ _ _ _ _ (by decide),
    run_cons, he, hs, Option.bind_some]
  simpa [run_nil, push] using run_blanks l 0 1 1 [] ([] : Word m) le_rfl

private theorem marked_of_run {n : ℕ} {w : Word m} {rest : List Bool}
    (hs : dirs w = List.replicate n false ++ rest)
    (hr : run w ⟨2, push n 1 []⟩ = some ⟨1, []⟩) :
    ∃ (k l : ℕ) (e : Letter m false 1), n = k+1+l ∧ w = marked k l e := by
  induction n generalizing w with
  | zero =>
    have h := (closed_tail hr).2
    norm_num at h
  | succ n ih =>
    cases w with
    | nil => simp [List.replicate_succ] at hs
    | cons e w =>
      simp only [dirs_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hs
      obtain ⟨a, ha⟩ : ∃ a, e.edge = .V a := by
        cases he : e.edge with
        | H k => simp [he, Edge.isHorizontal] at hs
        | V k => exact ⟨_, rfl⟩
      rw [run_cons, ha] at hr
      have hstep : step ⟨2, push (n+1) 1 []⟩ (.V a) =
          if 1 ≤ 2 - (a : ℤ) then some ⟨2 - (a : ℤ), push n 1 []⟩ else none := by
        simp [step, push]
      rw [hstep] at hr
      split at hr
      next h =>
        rw [Option.bind_some] at hr
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
        · obtain ⟨k, l, f, hn, hw⟩ := ih hs.2 (by simpa using hr)
          refine ⟨k+1, l, f, by omega, ?_⟩
          rw [blank_unique e ha, hw, marked, marked, List.replicate_succ]
          rfl
        · have hrun : run w ⟨1, push (0+n) 1 []⟩ = some ⟨1, []⟩ := by simpa using hr
          obtain ⟨v, hv, _, ht⟩ := strip_vertical hs.2 hrun
          have hv0 := (closed_tail ht).1
          refine ⟨0, n, ⟨e, ha⟩, by omega, ?_⟩
          rw [hv, hv0, List.append_nil]
          rfl
      next => contradiction

/-- The free position is zero-based in the last block of m vertical
edges. Its unique nonzero grade is one, with m choices of color. -/
def doubleWord (i : Fin m) (e : Letter m false 1) : Word m :=
  full m :: full m :: (List.replicate m (blank m) ++ marked i.val (m-1-i.val) e)

private theorem doubleWord_inj {i j : Fin m} {e f : Letter m false 1}
    (h : doubleWord i e = doubleWord j f) : i = j ∧ e = f := by
  have he := List.append_cancel_left (List.cons.inj (List.cons.inj h).2).2
  obtain ⟨h₁, h₂⟩ := marked_inj he
  exact ⟨Fin.ext h₁, h₂⟩

private theorem doubleWord_valid (i : Fin m) (e : Letter m false 1) :
    dirs (doubleWord i e) = doubleBlock m ∧
      Connected m ((doubleWord i e).map ColoredEdge.edge) 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have he : e.val.edge = .V 1 := e.property
  have hfull : (full m).edge = .H m := rfl
  constructor
  · simp only [doubleWord, dirs_cons, hfull, Edge.isHorizontal, dirs_append, dirs_blanks,
      marked, he, doubleBlock]
    rw [← List.replicate_succ, ← List.replicate_add, ← List.replicate_add,
      show m + (i.val + (m-1-i.val+1)) = 2*m by omega]
  · apply connected_iff.mpr
    refine ⟨?_, ?_⟩
    · refine ⟨m-1, ((full m :: (List.replicate m (blank m) ++
        marked i.val (m-1-i.val) e)).map ColoredEdge.edge), ?_, ?_⟩
      · rw [Nat.sub_add_cancel hm]
        rfl
      · rw [Nat.sub_add_cancel hm]
        change run (full m :: _) ⟨1, [⟨m,1⟩]⟩ = some ⟨1, []⟩
        rw [run_cons, hfull]
        have hs : step ⟨1, [⟨m,1⟩]⟩ (.H m) =
            some ⟨2, push (0+m) 2 (push m 1 [])⟩ := by simp [step, push, hm.ne']
        rw [hs, Option.bind_some, run_blanks _ _ _ _ _ _ le_rfl]
        have h := marked_run i.val (m-1-i.val) e
        rw [show i.val+1+(m-1-i.val) = m by omega] at h
        exact h
    · intro a ha
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      exact c.legal

/-- A connected word starting with E² N^(2m) has no further edges.
The bijection also recovers the marked edge and its color. -/
theorem double_block_recovery {w : Word m} {rest : List Bool}
    (hs : dirs w = doubleBlock m ++ rest) (hc : Connected m (w.map ColoredEdge.edge) 0) :
    rest = [] ∧ ∃ (i : Fin m) (e : Letter m false 1), w = doubleWord i e := by
  obtain ⟨a, v, hword, hrun⟩ := connected_node hc
  cases w with
  | nil => simp at hword
  | cons x w =>
    obtain ⟨hx, rfl⟩ := List.cons.inj hword
    have ha : a+1 ≤ m := by simpa [hx, Edge.grade] using x.legal
    cases w with
    | nil => simp [doubleBlock] at hs
    | cons y w =>
      simp only [dirs_cons, doubleBlock, List.cons_append, List.cons.injEq] at hs
      obtain ⟨b, hy⟩ : ∃ b, y.edge = .H b := by
        cases he : y.edge with
        | H k => exact ⟨_, rfl⟩
        | V k => simp [he, Edge.isHorizontal] at hs
      have hb : b ≤ m := by simpa [hy, Edge.grade] using y.legal
      change run (y :: w) ⟨1, [⟨a+1, 1⟩]⟩ = some ⟨1, []⟩ at hrun
      rw [run_cons, hy] at hrun
      have hstep : step ⟨1, [⟨a+1, 1⟩]⟩ (.H b) =
          some ⟨2, push (0+b) 2 (push (a+1) 1 [])⟩ := by simp [step, push]
      rw [hstep, Option.bind_some] at hrun
      have hw := hs.2.2
      let left := 2*m - (b+(a+1))
      rw [show 2*m = b + (a+1 + left) by dsimp [left]; omega,
        List.replicate_add, List.replicate_add, List.append_assoc, List.append_assoc] at hw
      obtain ⟨u, hu, hd, ht⟩ := strip_vertical hw hrun
      obtain ⟨k, l, e, hkl, he⟩ := marked_of_run hd ht
      have hlen := congrArg List.length hd
      simp only [he, marked, dirs_length, List.length_append, List.length_cons,
        List.length_replicate] at hlen
      have hab : a+1 = m ∧ b = m ∧ rest.length = 0 := by dsimp [left] at hlen; omega
      have hx' : x = full m := full_unique x (by rw [hx, hab.1])
      have hy' : y = full m := full_unique y (by rw [hy, hab.2.1])
      refine ⟨List.length_eq_zero_iff.mp hab.2.2, ⟨k, by omega⟩, e, ?_⟩
      simp only [hx', hy', hu, he, hab.2.1, show l = m-1-k by omega, doubleWord]

/-- Proposition 4.16, Claim 1. The connected count is m² at one period. -/
theorem double_count (m : ℕ) (hm : 3 ≤ m) : pathCount m (doubleBlock m) 0 = m^2 := by
  let T := {w : Word m // dirs w = doubleBlock m ∧ Connected m (w.map ColoredEdge.edge) 0}
  let f : Fin m × Letter m false 1 → T := fun p => ⟨doubleWord p.1 p.2, doubleWord_valid _ _⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i, e⟩ ⟨j, g⟩ he
      have h := doubleWord_inj (i := i) (j := j) (e := e) (f := g) (congrArg Subtype.val he)
      exact Prod.ext h.1 h.2
    · intro w
      obtain ⟨i, e, he⟩ := (double_block_recovery (rest := []) (by
        rw [List.append_nil]; exact w.property.1) w.property.2).2
      exact ⟨(i, e), Subtype.ext he.symm⟩
  unfold pathCount
  rw [Nat.card_congr (connectedPathEquiv m 0 (doubleBlock m))]
  change Nat.card T = _
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, card_letter _ _ _ (by omega)]
  simp [sq]

/-- Proposition 4.16, Claim 2. Each second or later period contradicts
the forced closure at the end of the first period. -/
theorem double_vanish (m n : ℕ) (hn : 2 ≤ n) :
    pathCount m (List.replicate n (doubleBlock m)).flatten 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k, List.replicate_succ, List.flatten_cons]
  unfold pathCount
  rw [Nat.card_congr (connectedPathEquiv _ _ _)]
  let T := {w : Word m // dirs w = doubleBlock m ++ (List.replicate (k+1) (doubleBlock m)).flatten ∧
    Connected m (w.map ColoredEdge.edge) 0}
  have : IsEmpty T := by
    refine ⟨fun w => ?_⟩
    have h := (double_block_recovery w.property.1 w.property.2).1
    simp [List.replicate_succ, doubleBlock] at h
  change Nat.card T = 0
  simp

/-- Proposition 4.16, Claim 3, for the debt-zero entry in Definition 4.11. -/
theorem double_series (m : ℕ) (hm : 3 ≤ m) :
    zeroBalance (rDebtSeries m 0 (listCycle (doubleBlock m))
      ⟨0, by simp [doubleBlock]⟩ ⟨0, by simp [doubleBlock]⟩) =
    PowerSeries.C ((m : ℚ)^2) * PowerSeries.X ^ (2*m+2) := by
  let U := doubleBlock m
  have hu : 0 < U.length := by simp [U, doubleBlock]
  have hl : 2*m+2 = U.length := by simp [U, doubleBlock]
  change zeroBalance (rDebtSeries m 0 (listCycle U) ⟨0, hu⟩ ⟨0, hu⟩) = _
  rw [closedCycleSeries_eq_expand_path m U hu]
  conv_rhs => rw [hl]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hd : U.length ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
    by_cases hk : k = 1
    · subst k
      simp [U, double_count m hm]
    · have hne : U.length * k ≠ U.length := by
        intro h
        apply hk
        exact Nat.eq_of_mul_eq_mul_left hu (by simpa using h)
      have hz : pathCount m (List.replicate k U).flatten 0 = 0 := by
        by_cases k0 : k = 0
        · subst k
          rw [← rDebtCount_closed_path_periods m U hu]
          exact rDebtCount_zero_of_le (by simp)
        exact double_vanish m k (by omega)
      simp [hz, hne]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hd]
    have hne : n ≠ U.length := by rintro rfl; exact hd (dvd_refl _)
    simp [hne]

end KroneckerAlgebraic.Supplement
