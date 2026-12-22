import KroneckerBLMMR410
import KroneckerBLMMRCanonicalFrame
import KroneckerDirectShadowCut

/-!
# The two support conditions and the primitive counting coefficient

The positive array is the production weighted count on the given frame.
The negative array is defined by reversing the path and interchanging the
axes. Neither definition refers to a moduli space or to a scattering wall.
The identification with the linear term uses only the counting series of
BLMMR410. The convolution balance is a separate combinatorial obligation.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive

open KroneckerStack KroneckerCompatibility KroneckerTight KroneckerDyck
open KroneckerWeights KroneckerColoring KroneckerSourceGradingDictionary
open KroneckerSourceIntervalCounts KroneckerDirectShadowBudget
open KroneckerSourceMaximalPath KroneckerSourcePartitionSums
open KroneckerPublishedEnumerationApplication
open scoped BigOperators

def directPlus (m r s p q : ℕ) : ℕ :=
  weightedCount (SourceTight (m := m) (N := r + s) (pathShape r s) p q)

def directMinus (m r s p q : ℕ) : ℕ := directPlus m s r q p

/-- Total grade zero determines every edge, including edges of grade zero. -/
private theorem zero_grading (m N : ℕ) (shape : ℕ → Bool) (d : Grades m N) :
    SourceTight shape 0 0 d ↔ d = fun _ => 0 := by
  constructor
  · intro ht
    funext i
    apply Fin.ext
    have hi := KroneckerSourceGradeBounds.source_grade_bound (a := 0) (b := 0) ht i
    exact Nat.eq_zero_of_le_zero hi
  · intro he
    subst d
    let z : Grades m N := fun _ => 0
    have hv (v : ℕ) (hle : v < N) : ¬ PositiveV (rawTrace shape z) v := by
      rintro ⟨k, hk, heq⟩
      rw [raw_before shape z v hle] at heq
      cases hshape : shape v <;> simp [hshape, z] at heq
      omega
    change SourceTight shape 0 0 z
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v _ hle _ hp
      exact (hv v hle hp).elim
    · rw [KroneckerSourceGradeBounds.horizontal_formula]
      simp [KroneckerSourceGradeBounds.hPart, z]
    · rw [KroneckerSourceGradeBounds.vertical_formula]
      simp [KroneckerSourceGradeBounds.vPart, z]
    · intro v hle hp
      exact (hv v hle hp).elim

theorem directPlus_origin (m r s : ℕ) : directPlus m r s 0 0 = 1 := by
  classical
  simp [directPlus, weightedCount, zero_grading, weight]

theorem directMinus_origin (m r s : ℕ) : directMinus m r s 0 0 = 1 :=
  directPlus_origin m s r

/-- Cut at a minimum of the debt walk. The first two conclusions of
`budget_decomposition` suffice, with no determinant-one hypothesis. -/
theorem positive_shadow_cost {E : ℕ → Edge} {N : ℕ} {r s : ℤ} {φ : ℕ → ℤ}
    (hN : 0 < N) (hE : Function.Periodic E N) (hs : 0 < s)
    (hstep : ∀ i, φ (i+1) = φ i + s * hFlag (E i) - r * vFlag (E i))
    (hbound : ∀ i, 0 ≤ φ i ∧ φ i < r+s)
    (hc : CyclicCompatible E N) (hsupp : ShadowSupport E N)
    (hneg : debt E N ≤ 0) (hnz : 0 < hWeight E 0 N + vWeight E 0 N) :
    0 < cost E r s 0 N := by
  obtain ⟨c,hcN,hmin⟩ := exists_min_cut hE hN hneg
  let F := fun k => E (c+k)
  have hcF := cyclicCompatible_shift_forward hE hcN hc
  have hlinear : LinearCompatible F N := by
    intro u v huv hv huP hvP
    simpa only [ite_eq_left huv.le] using hcF u v (huv.trans hv) hv huP hvP
  have hsF := support_linear_of_last_min (support_shift hE hcN hsupp) hmin
  have hstepF : ∀ i, φ (c+(i+1)) = φ (c+i) +
      s * hFlag (F i) - r * vFlag (F i) := by
    intro i
    simpa only [Nat.add_assoc] using hstep (c+i)
  have hboundF : ∀ i, 0 ≤ φ (c+i) ∧ φ (c+i) < r+s := fun i => hbound (c+i)
  have hb := budget_decomposition hsF hmin
    (fun u e he hp hf => shadow_cost_positive hs hstepF hboundF hlinear he hp hf)
    0 (Nat.zero_le _) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact le_rfl)
  rw [← cost_shift_period hE r s c]
  refine lt_of_le_of_ne hb.1 ?_
  intro hz
  have hzero : ZeroOn F 0 N := hb.2.1 hz.symm
  have hsum : hWeight F 0 N + vWeight F 0 N = 0 := by
    unfold hWeight vWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
    rw [grade_split, hzero i hl hu, Nat.cast_zero]
  -- Setting (r,s) = (1,−1) in cost is the sum of the two grades.
  have ht : cost F 1 (-1) 0 N = cost E 1 (-1) 0 N := cost_shift_period hE 1 (-1) c
  have hse : hWeight F 0 N + vWeight F 0 N = hWeight E 0 N + vWeight E 0 N := by
    simpa [cost] using ht
  exact (ne_of_gt hnz) (hse.symm.trans hsum)

/-- The sign condition works on the entire strip q ≤ s and includes p = 0. -/
theorem sourceTight_positive {m r s p q : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hq : q ≤ s) (hnz : p + q ≠ 0)
    {d : Grades m (r+s)} (ht : SourceTight (pathShape r s) p q d) :
    0 < (r : ℤ) * q - (s : ℤ) * p := by
  let g := representative d
  let E := trace (pathShape r s) g
  let φ := fun i => (coord r s i : ℤ)
  have hg : Tight (pathShape r s) p q g :=
    (source_tight_iff_representative _ _ _ d).mp ht
  have hN : 0 < r+s := by omega
  have hp : Function.Periodic E (r+s) := KroneckerSourceCompatibility.trace_periodic _ g
  have hbounds : ∀ i, 0 ≤ φ i ∧ φ i < (r : ℤ) + s := by
    intro i
    dsimp only [φ]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    exact_mod_cast coord_bound hN i
  have hh : hWeight E 0 (r+s) = (q : ℤ) := (hWeight_total _ g).trans hg.2.1
  have hv : vWeight E 0 (r+s) = (p : ℤ) := (vWeight_total _ g).trans hg.2.2.1
  have hneg : debt E (r+s) ≤ 0 := by
    have hd := KroneckerSourceIntervalCounts.debt_interval E 0 (r+s) (Nat.zero_le _)
    have hc : KroneckerSourceIntervalCounts.vCount E 0 (r+s) = (s : ℤ) := by
      change KroneckerSourceIntervalCounts.vCount (trace (pathShape r s) g) 0 (r+s) = _
      rw [vCount_edges, (path_dimensions hr hs).2]
    have hz : debt E 0 = 0 := rfl
    omega
  have hw : 0 < hWeight E 0 (r+s) + vWeight E 0 (r+s) := by omega
  have hstep := KroneckerDirectCoprimePosition.trace_coordinate_step (N := r+s) hr hs rfl g
  have hpos := positive_shadow_cost (r := r) (φ := φ) hN hp (show (0 : ℤ) < s by omega)
    hstep hbounds hg.1 hg.2.2.2 hneg hw
  unfold cost at hpos
  rwa [hh,hv] at hpos

theorem directPlus_zero {m r s p q : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hq : q ≤ s) (hnz : p + q ≠ 0) (hd : (r : ℤ) * q - (s : ℤ) * p ≤ 0) :
    directPlus m r s p q = 0 := by
  classical
  unfold directPlus weightedCount
  apply Finset.sum_eq_zero
  intro d _
  exact ite_eq_right (fun ht => (not_lt_of_ge hd) (sourceTight_positive hr hs hq hnz (d := d) ht))

theorem directMinus_zero {m r s p q : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hp : p ≤ r) (hnz : p + q ≠ 0) (hd : 0 ≤ (r : ℤ) * q - (s : ℤ) * p) :
    directMinus m r s p q = 0 := by
  unfold directMinus
  exact directPlus_zero hs hr hp (by omega) (by linarith)

/-- Translating the canonical frame once makes both side inequalities strict. -/
theorem strict_frame {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ r s : ℕ, a < r ∧ b < s ∧ (r : ℤ) * b - (s : ℤ) * a = 1 := by
  obtain ⟨hx,hy,_,hd⟩ := BLMMR410.Canonical.admissible ha hb
  refine ⟨BLMMR410.Canonical.width a b + a, BLMMR410.Canonical.height a b + b,
    by omega, by omega, ?_⟩
  rw [hc.gcd_eq_one] at hd
  norm_num at hd
  push_cast
  linarith

/-- The linear coefficient of the actual counting series on any such frame.
No wall equation, geometric normalization or Euler identity is used. -/
theorem counting_linear {m a b r s : ℕ}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hr : a ≤ r) (hs : b ≤ s) (hd : (r : ℤ) * b - (s : ℤ) * a = 1) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (directPlus m r s a b : ℚ) := by
  let B := BLMMR410.witness
  let total (u v : ℕ) : ℚ :=
    ∑ P : Nat.Partition u × Nat.Partition v, (B.lambda u v P : ℚ) *
      sigWeight (incoming m).coeff (incoming m).coeff P
  have h := B.expansion m a b 1 hm ha hb hc (by decide)
  change PowerSeries.coeff 1 (B.wall m a b) = total (1 * a) (1 * b) at h
  have hdet : (a : ℤ) * s - (b : ℤ) * r = -(Nat.gcd a b : ℕ) := by
    rw [hc.gcd_eq_one]
    norm_num
    linarith
  have hmax := dyck_maximal (ha.trans_le hr) (hb.trans_le hs)
  calc
    _ = total a b := by simpa only [one_mul] using h
    _ = partitionSum (r+s) a b (pathShape r s) (incoming m).coeff (incoming m).coeff := by
      unfold total partitionSum
      apply Finset.sum_congr rfl
      intro P _
      rw [B.count a b r s (pathShape r s) ha hb hr hs hmax hdet P]
    _ = _ := incoming_partition_enumeration m (r+s) a b (pathShape r s)

end BLMMRPrimitive
end
