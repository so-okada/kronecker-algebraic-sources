import Mathlib
import KroneckerOrdinarySingularEuler

/-!
# Cancellation of the connecting ranks for two pairs

For a pair (X,A), let p n denote the rank of the connecting map from
relative degree n to absolute degree n−1. The rank identity from exactness
has two successive terms p n and p (n+1). Their alternating sum vanishes
when the initial and final connecting ranks vanish. This file isolates
that calculation from the construction of the relative homology groups.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler
open scoped BigOperators

/-- The two pairs have a common relative rank sequence r. The connecting
ranks p and q may differ. The rank identities and the existence of a
common relative sequence are explicit hypotheses. -/
def CommonRelativeRanks (X Y A B : TopCat.{0}) : Prop :=
  ∃ r p q : ℕ → ℕ, (Function.support p).Finite ∧ (Function.support q).Finite ∧
    p 0 = 0 ∧ q 0 = 0 ∧
    (∀ n, (betti X n : ℤ) - betti A n = (r n : ℤ) - p n - p (n+1)) ∧
    (∀ n, (betti Y n : ℤ) - betti B n = (r n : ℤ) - q n - q (n+1))

private theorem rank_cutoff {f : ℕ → ℕ} (hf : (Function.support f).Finite) :
    ∃ N : ℕ, ∀ n ≥ N, f n = 0 := by
  refine ⟨hf.toFinset.sup id + 1, ?_⟩
  intro n hn
  by_contra h
  have hm : n ∈ hf.toFinset := hf.mem_toFinset.mpr h
  have hu : n ≤ hf.toFinset.sup id := Finset.le_sup (f := id) hm
  omega

private theorem euler_range {X : TopCat.{0}} (hx : Admissible X)
    (N : ℕ) (h : ∀ n ≥ N, betti X n = 0) :
    ordinaryEuler X hx = ∑ n ∈ Finset.range N, (-1 : ℤ)^n * (betti X n : ℤ) := by
  unfold ordinaryEuler
  apply finsum_eq_sum_of_support_subset
  intro n hn
  apply Finset.mem_range.mpr
  by_contra hne
  exact hn (by simp [h n (le_of_not_gt hne)])

/-- In a truncation through degree N−1 the only boundary term is the
rank of the connecting map in degree N with sign (−1)^N. -/
theorem alternating_relative (x a r p : ℕ → ℕ) (hp : p 0 = 0)
    (he : ∀ n, (x n : ℤ) - a n = (r n : ℤ) - p n - p (n+1)) (N : ℕ) :
    (∑ n ∈ Finset.range N, (-1 : ℤ)^n * (x n : ℤ)) -
      (∑ n ∈ Finset.range N, (-1 : ℤ)^n * (a n : ℤ)) =
    (∑ n ∈ Finset.range N, (-1 : ℤ)^n * (r n : ℤ)) + (-1 : ℤ)^N * p N := by
  induction N with
  | zero => simp [hp]
  | succ N ih =>
    simp only [Finset.sum_range_succ, pow_succ]
    linear_combination ih + (-1 : ℤ)^N * he N

theorem euler_relative {X Y A B : TopCat.{0}}
    (hx : Admissible X) (hy : Admissible Y) (ha : Admissible A) (hb : Admissible B)
    (h : CommonRelativeRanks X Y A B) :
    ordinaryEuler X hx - ordinaryEuler A ha = ordinaryEuler Y hy - ordinaryEuler B hb := by
  obtain ⟨r, p, q, hp, hq, hp₀, hq₀, hxA, hyB⟩ := h
  obtain ⟨i, hi⟩ := rank_cutoff hx.2
  obtain ⟨j, hj⟩ := rank_cutoff hy.2
  obtain ⟨k, hk⟩ := rank_cutoff ha.2
  obtain ⟨l, hl⟩ := rank_cutoff hb.2
  obtain ⟨u, hu⟩ := rank_cutoff hp
  obtain ⟨v, hv⟩ := rank_cutoff hq
  let N := i+j+k+l+u+v
  rw [euler_range hx N (fun n hn => hi n (by omega)),
    euler_range ha N (fun n hn => hk n (by omega)),
    euler_range hy N (fun n hn => hj n (by omega)),
    euler_range hb N (fun n hn => hl n (by omega)),
    alternating_relative _ _ r p hp₀ hxA N, alternating_relative _ _ r q hq₀ hyB N,
    hu N (by omega), hv N (by omega)]

end BLMMRPrimitive.Flags
