import KroneckerPaperNodes
import KroneckerNaturalNodes

/-! A height description of h-precursors for arbitrary natural grades.
An occurrence of index i is the manuscript edge U_(i+1). Its starting
boundary has index i. Heights are signed, including on unsuccessful prefixes.
The partial statement only assumes validity up to the requested boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace KroneckerPredecessor
variable {n : ℕ} {U : Word n} {p : Fin n → Fin n} {m : ℕ}

/-- Definition 2.6(1) (`def:precursor-height`, p. 6).
The total horizontal grade less the number of vertical edges. -/
def hPrecHeight (U : Word n) (k : ℕ) : ℤ :=
  (horizontalGrade U k : ℤ) - (verticalCount U k : ℤ)

/-- Definition 2.6(2) (`def:precursor-height`, p. 6).
The set hPrecBoundaries in the manuscript for the vertical edge of zero-based index r. -/
def heightBoundaries (U : Word n) (r : Fin n) : Set ℕ :=
  {k | k ≤ r.val ∧ hPrecHeight U k ≤ hPrecHeight U (r.val + 1)}

private def unused (U : Word n) (p : Fin n → Fin n) (k : ℕ) (x : Fin n) : ℤ :=
  (capacity U k x : ℤ) - (load U p k x : ℤ)

private theorem height_sum (U : Word n) (p : Fin n → Fin n) (k : ℕ) :
    hPrecHeight U k = ∑ x, unused U p k x := by
  unfold hPrecHeight horizontalGrade unused
  rw [← sum_load U p k, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]

private theorem unused_nonneg (hp : ValidThrough U p m) (hm : m ≤ n)
    {k : ℕ} (hk : k ≤ m) (x : Fin n) : 0 ≤ unused U p k x := by
  have h := load_le_capacity U p (hk.trans hm) (valid_mono hp hk) x
  unfold unused
  omega

/-- While the owner of r has credit, the greedy rule cannot charge
a horizontal occurrence strictly before that owner. -/
private theorem earlier_unchanged (hp : ValidThrough U p m)
    {r : Fin n} (hr : r.val < m) (hv : ¬ IsHorizontal U r)
    {y : Fin n} (hy : y.val < (p r).val)
    {k : ℕ} (hk : (p r).val ≤ k) (hkr : k ≤ r.val + 1) :
    unused U p k y = unused U p (r.val + 1) y := by
  obtain ⟨hh, hpr, hcredit, _⟩ := hp r hr hv
  have eqload : load U p (r.val + 1) y = load U p k y := by
    unfold load
    symm
    apply Finset.sum_subset
    · intro t ht
      exact mem_prefix.mpr ((mem_prefix.mp ht).trans_le hkr)
    · intro t ht htk
      have ht1 := mem_prefix.mp ht
      have ht2 : k ≤ t.val := Nat.le_of_not_gt (fun h => htk (mem_prefix.mpr h))
      apply ite_eq_right
      rintro ⟨htv, hty⟩
      have hlt : (p r).val < t.val := by
        by_contra! h
        have he : t = p r := Fin.ext (by omega)
        exact htv (he.symm ▸ hh)
      have hc := (load_mono U p (show t.val ≤ r.val by omega) (p r)).trans_lt hcredit
      have hlast := (hp t (by omega) htv).2.2.2 (p r) hh hlt hc
      rw [hty] at hlast
      omega
  have hcap : capacity U k y = capacity U (r.val + 1) y := by
    simp [capacity, show y.val < k by omega, show y.val < r.val + 1 by omega]
  unfold unused
  rw [eqload, hcap]

/-- Exactly the starting boundary of the selected edge is greatest.
All later occurrences have consumed their grades when r is charged. -/
theorem height_greatest (hp : ValidThrough U p m) (hm : m ≤ n)
    {r : Fin n} (hr : r.val < m) (hv : ¬ IsHorizontal U r) :
    IsGreatest (heightBoundaries U r) (p r).val := by
  obtain ⟨hh, hpr, _, hlast⟩ := hp r hr hv
  have hyzero (y : Fin n) (hy : (p r).val < y.val) :
      unused U p (r.val + 1) y = 0 := by
    have hn := unused_nonneg hp hm (show r.val + 1 ≤ m by omega) y
    have hcap : capacity U (r.val + 1) y ≤ load U p r.val y := by
      unfold capacity
      split_ifs with hc
      · have hlt : y.val < r.val := by
          have hne : y.val ≠ r.val := fun he => hv ((Fin.ext he : y = r) ▸ hc.2)
          omega
        exact Nat.le_of_not_gt fun h => (not_le_of_gt hy) (hlast y hc.2 hlt h)
      · exact Nat.zero_le _
    have hmon := load_mono U p (show r.val ≤ r.val + 1 by omega) y
    unfold unused at hn ⊢
    omega
  constructor
  · refine ⟨hpr.le, ?_⟩
    rw [height_sum U p, height_sum U p]
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : y.val < (p r).val
    · exact (earlier_unchanged hp hr hv hy le_rfl (by omega)).le
    · have hn := unused_nonneg hp hm (show r.val + 1 ≤ m by omega) y
      have hz : capacity U (p r).val y = 0 := by simp [capacity, hy]
      unfold unused at hn ⊢
      omega
  · intro k hk
    obtain ⟨hkr, hle⟩ := hk
    by_contra! h
    have hstrict : hPrecHeight U (r.val + 1) < hPrecHeight U k := by
      rw [height_sum U p, height_sum U p]
      have owner : unused U p (r.val + 1) (p r) < unused U p k (p r) := by
        have hmon := load_mono U p hkr (p r)
        have hstep : load U p (r.val + 1) (p r) = load U p r.val (p r) + 1 := by
          simpa [hv] using load_succ U p r.isLt (p r)
        have hc : capacity U k (p r) = capacity U (r.val + 1) (p r) := by
          simp [capacity, h, show (p r).val < r.val + 1 by omega]
        unfold unused
        rw [hc]
        omega
      apply Finset.sum_lt_sum _ ⟨p r, Finset.mem_univ _, owner⟩
      intro y _
      rcases lt_trichotomy y.val (p r).val with hy | hy | hy
      · exact (earlier_unchanged hp hr hv hy h.le (by omega)).symm.le
      · rw [Fin.ext hy]
        exact owner.le
      · rw [hyzero y hy]
        exact unused_nonneg hp hm (by omega) y
    exact (not_lt_of_ge hle) hstrict

private theorem valid_prefix (U : Word n) {k : ℕ} (hk : k ≤ n)
    (h : ∀ t ≤ k, 0 ≤ hPrecHeight U t) :
    ∃ q, ValidThrough U q k := by
  induction k with
  | zero =>
    exact ⟨id, fun _ hv _ => False.elim (Nat.not_lt_zero _ hv)⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih (by omega) (fun t ht => h t (by omega))
    have hlast := h (k + 1) le_rfl
    unfold hPrecHeight at hlast
    exact valid_extend U q (by omega) hq (by omega)

/-- Lemma 2.7 (`lem:precursor-boundary`, p. 6).
Existence and uniqueness of the largest boundary, without an input
precursor. The prefix inequalities need only hold through this edge. -/
theorem height_boundary_unique (U : Word n) (r : Fin n) (hv : ¬ IsHorizontal U r)
    (h : ∀ t ≤ r.val + 1, 0 ≤ hPrecHeight U t) :
    ∃! b : ℕ, IsGreatest (heightBoundaries U r) b := by
  obtain ⟨p, hp⟩ := valid_prefix U r.isLt h
  have hmax := height_greatest hp r.isLt (Nat.lt_succ_self r.val) hv
  exact ⟨(p r).val, hmax, fun _ hb => hb.unique hmax⟩

/-- Lemma 2.9, Claim 1 (`lem:predecessor-uniqueness`, p. 7).
A greatest boundary is strictly before the vertical edge. The next
edge is horizontal, has positive grade and crosses the final level. -/
theorem height_boundary_spec (U : Word n) (r : Fin n) (hv : ¬ IsHorizontal U r)
    (h : ∀ t ≤ r.val + 1, 0 ≤ hPrecHeight U t) {b : ℕ}
    (hb : IsGreatest (heightBoundaries U r) b) :
    ∃ x : Fin n, x.val = b ∧ b < r.val ∧ IsHorizontal U x ∧ 0 < (U x).grade ∧
      hPrecHeight U b ≤ hPrecHeight U (r.val + 1) ∧
      ∀ k, b < k → k ≤ r.val → hPrecHeight U (r.val + 1) < hPrecHeight U k := by
  obtain ⟨p, hp⟩ := valid_prefix U r.isLt h
  have he := (height_greatest hp r.isLt (Nat.lt_succ_self r.val) hv).unique hb
  obtain ⟨hh, hlt, hpos, _⟩ := hp r (Nat.lt_succ_self r.val) hv
  refine ⟨p r, he, he ▸ hlt, hh, (Nat.zero_le _).trans_lt hpos, hb.1.2, ?_⟩
  intro k hk hkr
  exact lt_of_not_ge (fun hk' => (not_le_of_gt hk) (hb.2 ⟨hkr, hk'⟩))

/-- Equivalence on any prefix, even if a later boundary has negative height. -/
theorem validThrough_iff_height (U : Word n) (p : Fin n → Fin n) (hm : m ≤ n) :
    ValidThrough U p m ↔
      (∀ t ≤ m, 0 ≤ hPrecHeight U t) ∧
      ∀ r : Fin n, r.val < m → ¬ IsHorizontal U r →
        IsGreatest (heightBoundaries U r) (p r).val := by
  constructor
  · intro hp
    refine ⟨?_, fun _ hr hv => height_greatest hp hm hr hv⟩
    intro t ht
    rw [height_sum U p]
    exact Finset.sum_nonneg (fun x _ => unused_nonneg hp hm ht x)
  · rintro ⟨h, hmax⟩
    obtain ⟨q,hq⟩ := valid_prefix U hm h
    apply valid_congr hq
    intro r hr hv
    exact Fin.ext ((height_greatest hq hm hr hv).unique (hmax r hr hv))

/-- The greedy construction can reach r exactly when all prefix heights
through its end are nonnegative. Its owner is unique on that domain. -/
theorem height_index_exists_iff (U : Word n) (r : Fin n) (hv : ¬ IsHorizontal U r) :
    (∃! i : Fin n, ∃ p, ValidThrough U p (r.val + 1) ∧ p r = i) ↔
      ∀ t ≤ r.val + 1, 0 ≤ hPrecHeight U t := by
  constructor
  · rintro ⟨_, ⟨q,hq,_⟩, _⟩
    exact ((validThrough_iff_height U q r.isLt).mp hq).1
  · intro h
    obtain ⟨q,hq⟩ := valid_prefix U r.isLt h
    refine ⟨q r, ⟨q,hq,rfl⟩, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact valid_unique U p q hp hq r (Nat.lt_succ_self _) hv

end KroneckerPredecessor

namespace KroneckerNaturalPathGradings
open KroneckerPaperPaths
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerPredecessor (heightBoundaries hPrecHeight)
variable {P : TNEPath}

/-- Definition 2.8(2) (`def:stack`, p. 7).
The last-boundary formula on geometric edges, in zero-based indices. -/
def HeightPrecursor (g : Grading P) (p : Vertical P → Horizontal P) : Prop :=
  (∀ t ≤ P.steps.length, 0 ≤ hPrecHeight (occurrenceWord g) t) ∧
  ∀ v : Vertical P, IsGreatest (heightBoundaries (occurrenceWord g)
    ((edgeEquiv P).symm v.val)) (edgeIndex (p v).val)

private theorem height_of_greedy (g : Grading P) (p : Vertical P → Horizontal P)
    (hp : IsHPrecursor g p) : HeightPrecursor g p := by
  let W := occurrenceWord g
  let q := KroneckerPaperPathGradings.predecessorOccurrences (bounded g) p
  have hq : KroneckerPredecessor.ValidThrough W (KroneckerPredecessor.extend W q)
      P.steps.length :=
    (KroneckerPaperPathGradings.isPredecessor_iff (bounded g) p).mp
      ((KroneckerPaperPathGradings.isHPrecursor_iff (bounded g) p).mp hp)
  obtain ⟨hh, hi⟩ := (KroneckerPredecessor.validThrough_iff_height W _ le_rfl).mp hq
  refine ⟨hh, ?_⟩
  intro v
  let w : KroneckerPredecessor.Vertical W :=
    KroneckerPaperPathGradings.verticalEquiv (bounded g) v
  have h := hi w.val w.val.isLt w.property
  rw [KroneckerPredecessor.extend_vertical W q w] at h
  have he : q w = KroneckerPaperPathGradings.horizontalEquiv (bounded g) (p v) := by
    simp [q, w, KroneckerPaperPathGradings.predecessorOccurrences]
  rw [he] at h
  exact h

/-- Lemma 2.9, Claims 3 and 4. For every tNE path and every natural grading, the geometric greedy
predicate is equivalent to the signed height formula, including the empty path. -/
theorem isHPrecursor_iff_height (g : Grading P) (p : Vertical P → Horizontal P) :
    IsHPrecursor g p ↔ HeightPrecursor g p := by
  refine ⟨height_of_greedy g p, ?_⟩
  intro h
  obtain ⟨q,hq⟩ := (hPrecursor_exists_iff g).mpr (by
    intro k hk
    have ht := h.1 k hk
    unfold hPrecHeight at ht
    omega)
  have he : p = q := by
    funext v
    apply Subtype.ext
    apply (edgeEquiv P).symm.injective
    exact Fin.ext ((h.2 v).unique ((height_of_greedy g q hq).2 v))
  exact he.symm ▸ hq

/-- Definition 2.8(1) (`def:stack`, p. 7). The value is the one-based
E-index in the manuscript. The guard tests every boundary through v,
independently of all later edges and of any assignment map. -/
def hPrecEIdx (g : Grading P) (v : Vertical P) : Option ℕ := by
  classical
  exact if ∀ t ≤ edgeIndex v.val + 1, 0 ≤ hPrecHeight (occurrenceWord g) t then
    some (1 + sSup (heightBoundaries (occurrenceWord g) ((edgeEquiv P).symm v.val)))
  else none

/-- A negative prefix rules out the index even if the height recovers at v. -/
theorem hPrecEIdx_eq_none_iff (g : Grading P) (v : Vertical P) :
    hPrecEIdx g v = none ↔
      ∃ t ≤ edgeIndex v.val + 1, hPrecHeight (occurrenceWord g) t < 0 := by
  classical
  simp [hPrecEIdx]

private theorem vertical_occurrence (g : Grading P) (v : Vertical P) :
    ¬ KroneckerPredecessor.IsHorizontal (occurrenceWord g) ((edgeEquiv P).symm v.val) :=
  (KroneckerPaperPathGradings.verticalEquiv (bounded g) v).property

/-- Definition 2.8(1). On its domain the supremum is attained and equals
the largest candidate boundary in Lemma 2.7. -/
theorem hPrecEIdx_eq_some_iff (g : Grading P) (v : Vertical P) (b : ℕ) :
    hPrecEIdx g v = some (1 + b) ↔
      (∀ t ≤ edgeIndex v.val + 1, 0 ≤ hPrecHeight (occurrenceWord g) t) ∧
      IsGreatest (heightBoundaries (occurrenceWord g) ((edgeEquiv P).symm v.val)) b := by
  classical
  by_cases h : ∀ t ≤ edgeIndex v.val + 1, 0 ≤ hPrecHeight (occurrenceWord g) t
  · obtain ⟨c, hc, _⟩ := KroneckerPredecessor.height_boundary_unique _ _
      (vertical_occurrence g v) h
    rw [hPrecEIdx, ite_eq_left h, hc.csSup_eq]
    constructor
    · intro he
      have e : c = b := Nat.add_left_cancel (Option.some.inj he)
      exact ⟨h, e ▸ hc⟩
    · rintro ⟨_, hb⟩
      rw [hc.unique hb]
  · simp [hPrecEIdx, h]

/-- Lemma 2.9, Claim 3 (`lem:predecessor-uniqueness`, p. 7).
The greedy assignment need only exist up to and including v. -/
theorem hPrecEIdx_eq_some_iff_valid (g : Grading P) (v : Vertical P)
    (x : Fin P.steps.length) :
    hPrecEIdx g v = some (1 + x.val) ↔
      ∃ p, KroneckerPredecessor.ValidThrough (occurrenceWord g) p (edgeIndex v.val + 1) ∧
        p ((edgeEquiv P).symm v.val) = x := by
  let r := (edgeEquiv P).symm v.val
  have hv := vertical_occurrence g v
  rw [hPrecEIdx_eq_some_iff]
  constructor
  · rintro ⟨h, hx⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, _⟩ :=
      (KroneckerPredecessor.height_index_exists_iff _ r hv).mpr h
    exact ⟨p, hp, Fin.ext ((KroneckerPredecessor.height_greatest hp r.isLt
      (Nat.lt_succ_self r.val) hv).unique hx)⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨((KroneckerPredecessor.validThrough_iff_height _ p r.isLt).mp hp).1,
      KroneckerPredecessor.height_greatest hp r.isLt (Nat.lt_succ_self r.val) hv⟩

/-- Lemma 2.9, Claim 2. Testing only vertical edges suffices, since a
horizontal step adds a nonnegative grade. This includes paths without
vertical edges. -/
theorem hPrecEIdx_defined_iff (g : Grading P) :
    (∀ v : Vertical P, hPrecEIdx g v ≠ none) ↔
      ∀ k ≤ P.steps.length, 0 ≤ hPrecHeight (occurrenceWord g) k := by
  constructor
  · intro h k hk
    induction k with
    | zero => simp [hPrecHeight, KroneckerPredecessor.horizontalGrade]
    | succ k ih =>
      have hk' : k < P.steps.length := hk
      by_cases hx : KroneckerPredecessor.IsHorizontal (occurrenceWord g) ⟨k, hk'⟩
      · have hprev := ih hk'.le
        unfold hPrecHeight at hprev ⊢
        rw [KroneckerPredecessor.horizontalGrade_succ _ hk',
          KroneckerPredecessor.verticalCount_succ _ hk', ite_eq_left hx, ite_eq_right (not_not.mpr hx)]
        omega
      · let w : KroneckerPredecessor.Vertical (occurrenceWord g) := ⟨⟨k, hk'⟩, hx⟩
        obtain ⟨v, hv⟩ := (KroneckerPaperPathGradings.verticalEquiv (bounded g)).surjective w
        have he : edgeIndex v.val = k := congrArg (fun u => u.val.val) hv
        exact le_of_not_gt fun hn => h v ((hPrecEIdx_eq_none_iff g v).mpr
          ⟨k + 1, by rw [he], hn⟩)
  · intro h v hn
    obtain ⟨t, ht, hneg⟩ := (hPrecEIdx_eq_none_iff g v).mp hn
    exact (not_lt_of_ge (h t (ht.trans ((edgeEquiv P).symm v.val).isLt))) hneg

/-- Lemma 2.9, Claim 1. Each defined index selects an earlier horizontal
edge of positive grade. The conclusion uses the geometric grading. -/
theorem hPrecEIdx_horizontal (g : Grading P) (v : Vertical P)
    (h : hPrecEIdx g v ≠ none) :
    ∃ x : Horizontal P, hPrecEIdx g v = some (1 + edgeIndex x.val) ∧
      edgeIndex x.val < edgeIndex v.val ∧ 0 < g x.val := by
  have hnonneg : ∀ t ≤ edgeIndex v.val + 1, 0 ≤ hPrecHeight (occurrenceWord g) t :=
    fun t ht => le_of_not_gt fun hn => h ((hPrecEIdx_eq_none_iff g v).mpr ⟨t, ht, hn⟩)
  have hv := vertical_occurrence g v
  obtain ⟨b, hb, _⟩ := KroneckerPredecessor.height_boundary_unique _ _ hv hnonneg
  obtain ⟨i, hi, hlt, hh, hg, _⟩ :=
    KroneckerPredecessor.height_boundary_spec _ _ hv hnonneg hb
  obtain ⟨x, hx⟩ := (KroneckerPaperPathGradings.horizontalEquiv (bounded g)).surjective ⟨i, hh⟩
  have he : (edgeEquiv P).symm x.val = i := congrArg Subtype.val hx
  have hidx : edgeIndex x.val = b := congrArg Fin.val he |>.trans hi
  refine ⟨x, (hPrecEIdx_eq_some_iff g v _).mpr ⟨hnonneg, hidx.symm ▸ hb⟩,
    hidx.trans_lt hlt, ?_⟩
  change 0 < ((KroneckerPaperPathGradings.occurrenceWord (bounded g)) i).grade at hg
  rw [KroneckerPaperPathGradings.occurrenceWord_grade, ← he, Equiv.apply_symm_apply] at hg
  exact hg

/-- Definition 2.8(2) (`def:stack`, p. 7). Select the horizontal edge
at each defined index. If the domain is empty this is the empty map. -/
def hPrec (g : Grading P) (h : ∀ v : Vertical P, hPrecEIdx g v ≠ none) :
    Vertical P → Horizontal P :=
  fun v => (hPrecEIdx_horizontal g v (h v)).choose

/-- Definition 2.8(2), with the conversion from the zero-based edge index. -/
theorem hPrec_apply (g : Grading P) (h : ∀ v : Vertical P, hPrecEIdx g v ≠ none)
    (v : Vertical P) :
    hPrecEIdx g v = some (1 + edgeIndex (hPrec g h v).val) :=
  (hPrecEIdx_horizontal g v (h v)).choose_spec.1

/-- Lemma 2.9, Claim 4. A map satisfies the greedy criterion exactly
when every index exists and the map agrees with Definition 2.8(2). -/
theorem isHPrecursor_iff_eq_hPrec (g : Grading P) (p : Vertical P → Horizontal P) :
    IsHPrecursor g p ↔ ∃ h, p = hPrec g h := by
  rw [isHPrecursor_iff_height]
  constructor
  · intro hp
    have h := (hPrecEIdx_defined_iff g).mpr hp.1
    refine ⟨h, ?_⟩
    funext v
    apply Subtype.ext
    apply (edgeEquiv P).symm.injective
    apply Fin.ext
    exact (hp.2 v).unique (((hPrecEIdx_eq_some_iff g v _).mp (hPrec_apply g h v)).2)
  · rintro ⟨h, rfl⟩
    exact ⟨(hPrecEIdx_defined_iff g).mp h,
      fun v => ((hPrecEIdx_eq_some_iff g v _).mp (hPrec_apply g h v)).2⟩

end KroneckerNaturalPathGradings
