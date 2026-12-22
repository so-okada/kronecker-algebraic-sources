import KroneckerBLMMRShadowPosition
import KroneckerBLMMRFrameWindow

/-! Extraction and uniqueness of the root of a natural tight grading. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BLMMR410
open KroneckerStack KroneckerCompatibility KroneckerDyck KroneckerTight
open KroneckerSourceIntervalCounts KroneckerSourceHorizontalShadow
open KroneckerSourceNaturalGradings KroneckerSourceGradingDictionary
open KroneckerDirectShadowBudget KroneckerSourcePeriodicSums
open KroneckerSourcePartitions KroneckerSourcePartitionSums
variable {r : Ray}

def shift (E : ℕ → Edge) (i : ℕ) := fun j => E (i+j)

theorem shift_periodic {N : ℕ} {E : ℕ → Edge} (hp : Function.Periodic E N) (i : ℕ) :
    Function.Periodic (shift E i) N := by
  intro k
  simpa only [shift,Nat.add_assoc] using hp (i+k)

theorem shift_debt (E : ℕ → Edge) (i k : ℕ) :
    debt (shift E i) k = debt E (i+k) - debt E i := walk_shift _ E i k

theorem shift_sum {N : ℕ} {E : ℕ → Edge} (hp : Function.Periodic E N) (i : ℕ)
    (f : Edge → ℤ) :
    (∑ j ∈ Finset.Ico 0 N, f (shift E i j)) = ∑ j ∈ Finset.Ico 0 N, f (E j) := by
  unfold shift
  rw [interval_walk f (fun j => E (i+j)) 0 N (Nat.zero_le _),
    interval_walk f E 0 N (Nat.zero_le _), walk_shift, walk_add_period hp]
  simp [walk]

theorem shift_cyclic {N : ℕ} {E : ℕ → Edge} (hp : Function.Periodic E N) (hN : 0 < N)
    (i : ℕ) : CyclicCompatible (shift E i) N ↔ CyclicCompatible E N := by
  have h : shift E i = shift E (i%N) := by
    funext k
    unfold shift
    rw [← hp.map_mod_nat (i+k),← hp.map_mod_nat (i%N+k),Nat.mod_add_mod]
  rw [h]
  exact cyclicCompatible_shift hp (Nat.mod_lt _ hN)

theorem rooted_of_closure {N u e : ℕ} {E : ℕ → Edge} (hp : Function.Periodic E N)
    (_he : e < N) (hu : PositiveH E u) (hf : FirstClosure E u e)
    (hpre : ZeroOn E 0 u) (hpost : ZeroOn E (e+1) N) {n : ℕ} (hlen : e+1 = u+n) :
    RootComponent (shift E u) n ∧ ZeroOn (shift E u) n N := by
  have hue := hf.1
  have hr := first_return_debt hu hf
  constructor
  · apply (root_iff_first_return _ _).mpr
    refine ⟨by omega,by simpa only [PositiveH,shift,Nat.add_zero] using hu,?_,?_⟩
    · rw [shift_debt,← hlen,hr.1,sub_self]
    · intro j hj hj'
      rw [shift_debt]
      exact sub_ne_zero.mpr (hr.2 (u+j) (by omega) (by omega))
  · intro j hj hj'
    unfold shift
    by_cases h : u+j < N
    · exact hpost _ (by omega) h
    · rw [show u+j = u+j-N+N by omega,hp]
      exact hpre _ (Nat.zero_le _) (by omega)

namespace Frame
variable (D : Frame r)
abbrev edges (g : Fin D.n → ℕ) := naturalTrace D.shape g
abbrev word (g : Fin D.n → ℕ) (s : Fin r.g) := shift (D.edges g) (D.start s)
def Located (g : Fin D.n → ℕ) (s : Fin r.g) :=
  RootComponent (D.word g s) r.size ∧ ZeroOn (D.word g s) r.size D.n

theorem periodic (g : Fin D.n → ℕ) : Function.Periodic (D.edges g) D.n := by
  intro i
  simp only [edges,naturalTrace,Nat.add_mod_right]

theorem direction (g : Fin D.n → ℕ) (i : ℕ) :
    D.edges g i = if D.φ i < D.x then .H (D.edges g i).grade else .V (D.edges g i).grade := by
  have h : D.shape (i%D.n) = decide (D.φ i < D.x) := by
    rw [D.agrees _ (Nat.mod_lt _ D.positive)]
    unfold pathShape n
    rw [KroneckerDirectCoprimePosition.coord_mod]
    simp [φ]
  simp only [edges, naturalTrace, dite_eq_right D.positive.ne', h, decide_eq_true_eq]
  split <;> rfl

theorem coord_step_edges (g : Fin D.n → ℕ) (i : ℕ) :
    D.φ (i+1) = D.φ i + D.y * hFlag (D.edges g i) - D.x * vFlag (D.edges g i) := by
  rw [D.step,D.direction g i]
  split <;> simp [hFlag,vFlag,n]

theorem locate {g : Fin D.n → ℕ} (ht : NaturalTight D.shape r.a r.b g) :
    ∃ s, D.Located g s := by
  let E := D.edges g
  have hp : Function.Periodic E D.n := D.periodic g
  have htH : hWeight E 0 D.n = r.b := ht.2.1
  have hv : KroneckerSourceIntervalCounts.vCount E 0 D.n = D.y := by
    dsimp only [E,edges]
    rw [← encode_trace,raw_eq_representative,vCount_edges]
    exact D.maximal.1.2.1
  have hneg : debt E D.n ≤ 0 := by
    have h := KroneckerSourceIntervalCounts.debt_interval E 0 D.n (Nat.zero_le _)
    have hz : debt E 0 = 0 := rfl
    have hy := D.hy
    omega
  obtain ⟨c,hc,hmin⟩ := exists_min_cut hp D.positive hneg
  let F := shift E c
  have hcy := cyclicCompatible_shift_forward hp hc
    ((KroneckerSourceCompatibility.cyclic_iff hp).mp ht.1)
  have hlin : LinearCompatible F D.n := by
    intro u v huv hv hu' hv'
    have hw := hcy u v (huv.trans hv) hv hu' hv'
    rw [ite_eq_left huv.le] at hw
    exact hw
  have hs := support_linear_of_last_min
    (support_shift hp hc ((support_iff_internal E D.n).mp ht.2.2.2)) hmin
  have hstep (i : ℕ) : D.φ (c+(i+1)) = D.φ (c+i) +
      D.y * hFlag (F i) - D.x * vFlag (F i) := by
    rw [← Nat.add_assoc]
    exact D.coord_step_edges g (c+i)
  have htot : cost F D.x D.y 0 D.n = r.g := by
    change cost (fun k => E (c+k)) D.x D.y 0 D.n = _
    rw [cost_shift_period hp]
    unfold cost
    rw [htH,show vWeight E 0 D.n = r.a from ht.2.2.1]
    exact D.det
  obtain ⟨u,e,he,hu,hf,hpre,hpost,ha⟩ := D.single hc hs hmin hlin hstep htot
  have hue := hf.1
  have zero {i j : ℕ} (hz : ZeroOn F i j) : hWeight F i j = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    exact ((KroneckerSourceDominantShadow.zero_grade_iff _).mp (hz k h₁ h₂)).1
  have hw : hWeight F u (e+1) = r.b := by
    have h : hWeight F 0 D.n = r.b := (shift_sum hp c hGrade).trans htH
    rw [← KroneckerSourcePrefixBounds.horizontal_weight_add F 0 u D.n
      (Nat.zero_le _) (by omega),zero hpre,zero_add,
      ← KroneckerSourcePrefixBounds.horizontal_weight_add F u (e+1) D.n (by omega) he,
      zero hpost,add_zero] at h
    exact h
  have len := D.length_of_block hstep hf ha hw
  have hr := rooted_of_closure (shift_periodic hp c) he hu hf hpre hpost
    (show e+1 = u+r.size by unfold Ray.size; omega)
  obtain ⟨z,hz,hze,hz',hshift⟩ := D.crosses hc hue he ha
  have h₁ := (D.bounds (c+u)).1
  have h₂ := (D.bounds (c+e)).2
  let s : Fin r.g := ⟨(D.φ (c+u)).toNat,by omega⟩
  have hval : (s.val : ℤ) = D.φ (c+u) := Int.toNat_of_nonneg h₁
  rw [← hval,← offset_eq s] at hshift
  have hstart := D.start_add s
  have eq : D.word g s = shift F u := by
    funext k
    change E (D.start s+k) = E (c+(u+k))
    rcases hz' with h|h
    · rw [show D.start s+k = c+(u+k)+D.n by omega,hp]
    · rw [show D.start s+k = c+(u+k) by omega]
  exact ⟨s,by unfold Located; rw [eq]; exact hr⟩

theorem unique {g : Fin D.n → ℕ} {s t : Fin r.g} (hs : D.Located g s)
    (ht : D.Located g t) : s = t := by
  have aux (p q : Fin r.g) (hp : D.Located g p) (hq : D.Located g q) :
      D.start p ≤ D.start q := by
    by_contra! h
    have h₁ := D.start_add p
    have h₂ := D.start_add q
    have h₃ := offset_lt q
    let k := D.start p - D.start q
    have hk : 0 < k := by unfold k; omega
    have hk' : k < r.size := by unfold k Ray.size; omega
    have hpos := hq.1.2.2.2 k hk hk'
    have hpos' := hp.1.2.2.2 (r.size-k) (by omega) (by omega)
    have hzero := hq.1.2.2.1
    unfold word at hpos hpos' hzero
    rw [shift_debt,show D.start q+k = D.start p by unfold k; omega] at hpos
    rw [shift_debt,show D.start p+(r.size-k) = D.start q+r.size by unfold k; omega] at hpos'
    rw [shift_debt] at hzero
    omega
  have he := le_antisymm (aux s t hs ht) (aux t s ht hs)
  have hh := congrArg D.φ he
  rw [D.start_coord,D.start_coord] at hh
  exact Fin.ext (by exact_mod_cast hh)
end Frame
end BLMMR410
