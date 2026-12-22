import KroneckerBLMMRFrameArithmetic

/-! Tight gradings have one outermost shadow, even in nonprimitive dimensions. -/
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

private theorem seek {E : ℕ → Edge} {N : ℕ} {x y : ℤ}
    (hsupp : LinearSupport E N) (hmin : ∀ i, i ≤ N → debt E N ≤ debt E i)
    (s : ℕ) (hs : s ≤ N) (hc : Clean E s) (hp : 0 < cost E x y s N) :
    ∃ u e, s ≤ u ∧ e < N ∧ PositiveH E u ∧ FirstClosure E u e ∧
      ZeroOn E s u ∧ Clean E (e+1) ∧ cost E x y u N = cost E x y s N := by
  generalize hn : N-s = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have hsn : s < N := by
      by_contra! h
      have heq := Nat.le_antisymm hs h
      rw [heq] at hp
      simp [cost,hWeight,vWeight] at hp
    by_cases hh : PositiveH E s
    · obtain ⟨e,he,hf⟩ := closure_before_end hsn hh hmin
      exact ⟨s,e,le_rfl,he,hh,hf,fun i h₁ h₂ => by omega,clean_closure hc hh hf,rfl⟩
    have hz : (E s).grade = 0 := by
      cases h : E s with
      | H g =>
        have : g = 0 := by
          by_contra h'
          exact hh ⟨g,Nat.pos_of_ne_zero h',h⟩
        simp [Edge.grade,this]
      | V g => simpa only [h] using clean_vertical_zero (E:=E) hsn hc hsupp ⟨g,h⟩
    have eq := cost_add E x y (show s ≤ s+1 by omega) (show s+1 ≤ N by omega)
    rw [cost_zero_step hz, zero_add] at eq
    obtain ⟨u,e,hu,he,hh',hf,hz',hc',heq⟩ :=
      ih (N-(s+1)) (by omega) (s+1) hsn (clean_zero_step hc hz) (by omega) rfl
    refine ⟨u,e,by omega,he,hh',hf,?_,hc',heq.trans eq.symm⟩
    intro i hi hi'
    by_cases h : i = s
    · exact h.symm ▸ hz
    · exact hz' i (by omega) hi'

namespace Frame
variable (D : Frame r)

theorem single {E : ℕ → Edge} {c : ℕ} (hc : c < D.n)
    (hsupp : LinearSupport E D.n)
    (hmin : ∀ i, i ≤ D.n → debt E D.n ≤ debt E i)
    (hlin : LinearCompatible E D.n)
    (hstep : ∀ i, D.φ (c+(i+1)) = D.φ (c+i) +
      D.y * hFlag (E i) - D.x * vFlag (E i))
    (ht : cost E D.x D.y 0 D.n = r.g) :
    ∃ u e, e < D.n ∧ PositiveH E u ∧ FirstClosure E u e ∧
      ZeroOn E 0 u ∧ ZeroOn E (e+1) D.n ∧
      D.φ (c+u) + D.n - D.φ (c+e) ≤ r.g := by
  have hy : (0 : ℤ) < D.y := by exact_mod_cast D.ypos
  have bound (i : ℕ) : 0 ≤ D.φ (c+i) ∧ D.φ (c+i) < (D.x : ℤ)+D.y := by
    simpa only [n,Nat.cast_add] using D.bounds (c+i)
  have block (s e : ℕ) (he : e < D.n) (hp : PositiveH E s) (hf : FirstClosure E s e) :=
    shadow_cost_positive (d₁:=D.x) (φ:=fun i => D.φ (c+i)) hy hstep bound hlin he hp hf
  have tail := budget_decomposition hsupp hmin block
  have affordable (u e : ℕ) (he : e < D.n) (hu : PositiveH E u)
      (hf : FirstClosure E u e) (hclean : Clean E (e+1))
      (hcost : cost E D.x D.y u D.n ≤ r.g) :
      D.φ (c+u) + D.n - D.φ (c+e) ≤ r.g := by
    have h₁ := shadow_cost_bound (d₁:=D.x) (φ:=fun i => D.φ (c+i)) hy hstep hlin he hu hf
    have h₂ := (tail (e+1) he hclean).1
    have h₃ := cost_add E D.x D.y (show u ≤ e+1 from hf.1.trans (Nat.le_succ e))
      (show e+1 ≤ D.n from he)
    rw [show (D.n : ℤ) = (D.x : ℤ) + D.y by simp [n]]
    omega
  have hg := r.hg
  obtain ⟨u,e,_,he,hu,hf,hpre,hclean,heq⟩ :=
    seek (x:=D.x) (y:=D.y) hsupp hmin 0 (Nat.zero_le _)
      (by intro i hi; simp [show i = 0 by omega]) (by omega)
  have ha := affordable u e he hu hf hclean (by omega)
  refine ⟨u,e,he,hu,hf,hpre,?_,ha⟩
  have ht' := tail (e+1) he hclean
  apply ht'.2.1
  by_contra hne
  obtain ⟨v,f,hv,hf',hvp,hfc,_,hclean',heq'⟩ :=
    seek (x:=D.x) (y:=D.y) hsupp hmin (e+1) he hclean
      (lt_of_le_of_ne ht'.1 (Ne.symm hne))
  have hsum := cost_add E D.x D.y (show u ≤ e+1 from hf.1.trans (Nat.le_succ e)) (show e+1 ≤ D.n from he)
  have hpos := block u e he hu hf
  have ha' := affordable v f hf' hvp hfc hclean' (by omega)
  obtain ⟨z,hz,hze,hz',_⟩ := D.crosses hc hf.1 he ha
  obtain ⟨w,hw,hwf,hw',_⟩ := D.crosses hc hfc.1 hf' ha'
  omega

theorem length_of_block {E : ℕ → Edge} {c u e : ℕ}
    (hstep : ∀ i, D.φ (c+(i+1)) = D.φ (c+i) +
      D.y * hFlag (E i) - D.x * vFlag (E i))
    (hf : FirstClosure E u e)
    (ha : D.φ (c+u) + D.n - D.φ (c+e) ≤ r.g)
    (hw : hWeight E u (e+1) = r.b) : e = u + (r.a+r.b) := by
  have hue := hf.1
  have hv := hf.2.2.1
  unfold KroneckerSourceCompatibility.HEquality at hv
  rw [hw] at hv
  have hi := coordinate_interval (d₁:=D.x) (d₂:=D.y) (φ:=fun i => D.φ (c+i)) hstep (hue.trans (Nat.le_succ e))
  obtain ⟨k,hk⟩ := hf.2.1
  rw [hstep e, hk, hv] at hi
  simp only [hFlag,vFlag,mul_zero,mul_one,add_zero] at hi
  have h₁ := (D.bounds (c+u)).1
  have h₂ := (D.bounds (c+e)).2
  have hy : (r.g : ℤ) ≤ D.y := by
    have hq : 0 < r.q := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg r.g)
      have := r.height
      have := r.hb
      omega
    have := mul_le_mul_of_nonneg_right (show 1 ≤ r.q by omega) (Int.natCast_nonneg r.g)
    rw [one_mul, r.height] at this
    exact this.trans (by exact_mod_cast D.hy)
  have hdet := D.det
  have hN : (D.n : ℤ) = (D.x : ℤ)+D.y := by simp [n]
  have hc : KroneckerSourceIntervalCounts.hCount E u (e+1) = (r.a : ℤ)+1 := by
    have hpos : (0 : ℤ) < D.y := by exact_mod_cast D.ypos
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have := mul_le_mul_of_nonneg_left (show KroneckerSourceIntervalCounts.hCount E u (e+1) ≤
        (r.a : ℤ) by omega) hpos.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show (r.a : ℤ)+2 ≤
        KroneckerSourceIntervalCounts.hCount E u (e+1) by omega) hpos.le
      linarith
  have := counts_length E u (e+1)
  omega
end Frame
end BLMMR410
