import KroneckerAlgebraic.Supplement.Vertical
import KroneckerAlgebraic.RootDebt

/-! Lemma 4.13 of `kronecker-algebraic.tex`. The cycle starts with E at
vertex zero. A vertical run following that edge uses the entire available
debt before another horizontal edge can occur. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Supplement
open KroneckerStack
variable {m j d l : ℕ}

/-- Orientation word EN^m, indexed by its source vertices. -/
def singleCycle (m : ℕ) (i : Fin (m+1)) : Bool := decide (i.val = 0)

private theorem single_north (hl : l ≤ m) :
    cycleShape (singleCycle m) (cycleNext 0) l = List.replicate l false := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have h : i < l := by simpa using hi
  simp only [List.getElem_replicate, cycleShape, List.getElem_ofFn, ← cycleAdvance_succ]
  simp [singleCycle, cycleAdvance, Nat.mod_eq_of_lt (show i+1 < m+1 by omega)]

theorem single_shape (hl : l ≤ m) :
    cycleShape (singleCycle m) 0 (l+1) = true :: List.replicate l false := by
  rw [cycleShape_succ, single_north hl]
  simp [singleCycle]

private theorem path_run_iff (e : ColoredEdge m) (v : Word m) :
    IsRDebtColGrPath m j d (e :: v) ↔
      ∃ g, e.edge = .H g ∧ 0 < g ∧
        run v ⟨1, push g 1 []⟩ = some ⟨(d : ℤ)+1, push j 1 []⟩ := by
  have legal : ∀ a ∈ (e :: v).map ColoredEdge.edge, a.grade ≤ m := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.legal
  rw [IsRDebtColGrPath]
  split
  next hj =>
    subst j
    rw [connected_iff, and_iff_left legal]
    constructor
    · rintro ⟨k, tail, he, ht⟩
      obtain ⟨hhead, rfl⟩ := List.cons.inj he
      exact ⟨k+1, hhead, by omega, ht⟩
    · rintro ⟨g, he, hg, ht⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      exact ⟨k, v.map ColoredEdge.edge, by simp [he], ht⟩
  next hj =>
    constructor
    · rintro ⟨_, _, g, tail, hg, he, ht⟩
      obtain ⟨hhead, rfl⟩ := List.cons.inj he
      refine ⟨g, hhead, hg, ?_⟩
      simpa only [run, push, ite_eq_right hj, ite_eq_right hg.ne'] using ht
    · rintro ⟨g, he, hg, ht⟩
      refine ⟨Nat.pos_of_ne_zero hj, legal, g, v.map ColoredEdge.edge, hg,
        by simp [he], ?_⟩
      simpa only [run, push, ite_eq_right hj, ite_eq_right hg.ne'] using ht

private theorem single_run {v : Word m} {g : ℕ} (hg : g ≤ m)
    (hs : dirs v = cycleShape (singleCycle m) (cycleNext 0) l)
    (hr : run v ⟨1, push g 1 []⟩ = some ⟨(d : ℤ)+1, push j 1 []⟩) :
    d = 0 ∧ g = j+l ∧ v = List.replicate l (blank m) := by
  let k := min g l
  have hkg : k ≤ g := min_le_left _ _
  have hkl : k ≤ l := min_le_right _ _
  have shape : dirs v = List.replicate k false ++
      cycleShape (singleCycle m) (cycleAdvance (cycleNext 0) k) (l-k) := by
    rw [hs, ← single_north (hkg.trans hg), ← cycleShape_add, Nat.add_sub_of_le hkl]
  rw [show g = (g-k)+k from (Nat.sub_add_cancel hkg).symm] at hr
  obtain ⟨u, hv, hu, he⟩ := strip_vertical shape hr
  have hempty : u = [] := by
    by_cases h : k = g
    · rw [h, Nat.sub_self] at he
      exact (closed_tail he).1
    · have h : k = l := by dsimp [k] at *; omega
      have hlen := congrArg List.length hu
      simpa [h] using hlen
  subst u
  have hlen : l-k = 0 := by simpa using (congrArg List.length hu).symm
  have heq := Option.some.inj he
  have hb := congrArg State.balance heq
  have hstack := congrArg State.stack heq
  change (1 : ℤ) = d + 1 at hb
  change push (g-k) 1 [] = push j 1 [] at hstack
  have hj : g-k = j := by
    unfold push at hstack
    split_ifs at hstack <;> simp at hstack <;> omega
  exact ⟨by omega, by omega, by rw [hv, List.append_nil, show k = l by omega]⟩

/-- Index conditions of Lemma 4.13 with length l+1. For j=0 they
give 1 ≤ l ≤ m. For positive j they give 0 ≤ l ≤ m-j. -/
def SingleIndex (m j : ℕ) (a b : Fin (m+1)) (l : ℕ) : Prop :=
  a = 0 ∧ cycleAdvance 0 (l+1) = b ∧ 0 < j+l ∧ j+l ≤ m

/-- Lemma 4.13, Claim 1, in the colored stack model. The only free
choice is the color of the horizontal edge of grade j+l. -/
theorem single_classification (a b : Fin (m+1)) (w : Word m) (j d l : ℕ) :
    (w.length = l+1 ∧ Walk (singleCycle m) a b w ∧ IsRDebtColGrPath m j d w) ↔
    SingleIndex m j a b l ∧ d = 0 ∧
      ∃ e : Letter m true (j+l), w = e.val :: List.replicate l (blank m) := by
  constructor
  · rintro ⟨hl, hw, hp⟩
    cases w with
    | nil => simp at hl
    | cons e v =>
      obtain ⟨g, he, hg, hr⟩ := (path_run_iff e v).mp hp
      have hgm : g ≤ m := by simpa [he, Edge.grade] using e.legal
      obtain ⟨hs, hb⟩ := (walk_iff_shape _ _ _ _).mp hw
      rw [hl, cycleShape_succ, List.map_cons, he] at hs
      rw [hl] at hb
      have ha : a = 0 := by
        have h := (List.cons.inj hs).1.symm
        exact Fin.ext (by simpa [singleCycle, Edge.isHorizontal] using h)
      subst a
      obtain ⟨hd, hgl, hv⟩ := single_run hgm (List.cons.inj hs).2 hr
      subst g
      exact ⟨⟨rfl, hb, hg, hgm⟩, hd, ⟨e, he⟩, by rw [hv]⟩
  · rintro ⟨⟨rfl, rfl, hg, hm⟩, rfl, e, rfl⟩
    have he : e.val.edge = .H (j+l) := e.property
    refine ⟨by simp, ?_, (path_run_iff _ _).mpr ⟨j+l, he, hg, ?_⟩⟩
    · rw [walk_iff_shape, List.length_cons, List.length_replicate,
        single_shape (by omega)]
      change dirs _ = _ ∧ _
      simp [he, Edge.isHorizontal]
    · simpa only [List.append_nil, run_nil, Nat.cast_zero, zero_add] using
        run_blanks l j 1 1 [] ([] : Word m) le_rfl

/-- Lemma 4.13, Claim 1, with integer surplus and the occurrence predicate
of Definition 2.36. Negative values of d are excluded by the theorem. -/
theorem single_path_iff (a b : Fin (m+1)) (w : Word m) (j l : ℕ) (d : ℤ) :
    (w.length = l+1 ∧ Walk (singleCycle m) a b w ∧ RootDebt.Path (RootDebt.edges w) (l+1) j d) ↔
    SingleIndex m j a b l ∧ d = 0 ∧
      ∃ e : Letter m true (j+l), w = e.val :: List.replicate l (blank m) := by
  constructor
  · rintro ⟨hl, hw, hp⟩
    obtain ⟨hd, h⟩ := (RootDebt.path_iff hl).mp hp
    obtain ⟨hi, hz, he⟩ := (single_classification a b w j d.toNat l).mp ⟨hl, hw, h⟩
    exact ⟨hi, by omega, he⟩
  · rintro ⟨hi, rfl, he⟩
    obtain ⟨hl, hw, hp⟩ := (single_classification a b w j 0 l).mpr ⟨hi, rfl, he⟩
    exact ⟨hl, hw, (RootDebt.path_iff hl).mpr ⟨le_rfl, hp⟩⟩

/-- Lemma 4.13, Claim 3. The actual colored fiber is empty when any
index condition fails, also for negative surplus. -/
theorem single_empty {a b : Fin (m+1)} {z : ℤ}
    (h : ¬ (SingleIndex m j a b l ∧ z = 0)) :
    IsEmpty {w : Word m // w.length = l+1 ∧ Walk (singleCycle m) a b w ∧
      RootDebt.Path (RootDebt.edges w) (l+1) j z} := by
  refine ⟨fun w => ?_⟩
  obtain ⟨hi, hz, _⟩ := (single_path_iff _ _ _ _ _ _).mp w.property
  exact h ⟨hi, hz⟩

instance (m j : ℕ) (a b : Fin (m+1)) (l : ℕ) : Decidable (SingleIndex m j a b l) := by
  unfold SingleIndex
  infer_instance

/-- Lemma 4.13, Claims 2 and 3. All binomial counts, with the zero
cases included, for the entries used to form the counting matrices. -/
theorem single_count (m j : ℕ) (a b : Fin (m+1)) (l d : ℕ) :
    rDebtCount m j (singleCycle m) a b (l+1) d =
      if SingleIndex m j a b l ∧ d = 0 then m.choose (j+l) else 0 := by
  split
  next h =>
    rw [rDebtCount, ← card_letter m (j+l) true h.1.2.2.2]
    let f : Letter m true (j+l) → RDebtColGrPathWords m j d (singleCycle m) a b (l+1) :=
      fun e => ⟨e.val :: List.replicate l (blank m),
        (single_classification _ _ _ _ _ _).mpr ⟨h.1, h.2, e, rfl⟩⟩
    symm
    apply Nat.card_congr
    apply Equiv.ofBijective f
    constructor
    · intro x y he
      exact Subtype.ext (List.cons.inj (congrArg Subtype.val he)).1
    · intro w
      obtain ⟨_, _, e, he⟩ := (single_classification _ _ _ _ _ _).mp w.property
      exact ⟨e, Subtype.ext he.symm⟩
  next h =>
    rw [RootDebt.count_eq]
    have hi : IsEmpty {w : Word m // w.length = l+1 ∧ Walk (singleCycle m) a b w ∧
        RootDebt.Path (RootDebt.edges w) (l+1) j (d : ℤ)} :=
      single_empty (by simpa using h)
    simp

end KroneckerAlgebraic.Supplement
