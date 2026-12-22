import Mathlib
import KroneckerOrdinarySingularEuler

/-!
# Euler characteristic from projective bundle ranks

The hypothesis records the Betti numbers of the total space as a sum of
even shifts of the Betti numbers of the base. Work on the finite union of
the shifted supports so that the sums can be exchanged in every rank,
including rank zero.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler
open scoped BigOperators

def ProjectiveRanks (k : ℕ) (X Y : TopCat.{0}) : Prop :=
  ∀ n : ℕ, betti Y n = ∑ i ∈ Finset.range k,
    if 2 * i ≤ n then betti X (n - 2 * i) else 0

theorem euler_projective {k : ℕ} {X Y : TopCat.{0}}
    (hx : Admissible X) (hy : Admissible Y) (h : ProjectiveRanks k X Y) :
    ordinaryEuler Y hy = (k : ℤ) * ordinaryEuler X hx := by
  classical
  let S := hx.2.toFinset
  have hS (n : ℕ) (hn : betti X n ≠ 0) : n ∈ S := hx.2.mem_toFinset.mpr hn
  let R (i : ℕ) := S.image (fun n => n + 2 * i)
  let T := (Finset.range k).biUnion R
  let b (i n : ℕ) := if 2 * i ≤ n then betti X (n - 2 * i) else 0
  have hb (i n : ℕ) (hn : n ∉ R i) : b i n = 0 := by
    unfold b
    split
    next hle =>
      by_contra hne
      exact hn (Finset.mem_image.mpr ⟨n - 2 * i, hS _ hne, Nat.sub_add_cancel hle⟩)
    next => rfl
  have hsub (i : ℕ) (hi : i ∈ Finset.range k) : R i ⊆ T :=
    fun _ hn => Finset.mem_biUnion.mpr ⟨i, hi, hn⟩
  have hrank (n : ℕ) : betti Y n = ∑ i ∈ Finset.range k, b i n := h n
  have hY : ordinaryEuler Y hy = ∑ n ∈ T, (-1 : ℤ) ^ n * (betti Y n : ℤ) := by
    unfold ordinaryEuler
    apply finsum_eq_sum_of_support_subset
    intro n hn
    by_contra hout
    have hz : betti Y n = 0 := by
      rw [hrank]
      exact Finset.sum_eq_zero (fun i hi => hb i n (fun hni => hout (hsub i hi hni)))
    exact hn (by simp [hz])
  have hX : ordinaryEuler X hx = ∑ n ∈ S, (-1 : ℤ) ^ n * (betti X n : ℤ) := by
    unfold ordinaryEuler
    apply finsum_eq_sum_of_support_subset
    intro n hn
    exact hS n (fun hz => hn (by simp [hz]))
  have hshift (i : ℕ) (hi : i ∈ Finset.range k) :
      (∑ n ∈ T, (-1 : ℤ) ^ n * (b i n : ℤ)) = ordinaryEuler X hx := by
    trans ∑ n ∈ R i, (-1 : ℤ) ^ n * (b i n : ℤ)
    · symm
      apply Finset.sum_subset (hsub i hi)
      intro n _ hn
      simp [hb i n hn]
    · unfold R
      rw [Finset.sum_image, hX]
      · apply Finset.sum_congr rfl
        intro n _
        have he : b i (n + 2 * i) = betti X n := by
          unfold b
          rw [ite_eq_left (by omega : 2 * i ≤ n + 2 * i), Nat.add_sub_cancel]
        rw [he, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
      · intro n _ m _ he
        exact Nat.add_right_cancel he
  rw [hY]
  simp only [hrank, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ _i ∈ Finset.range k, ordinaryEuler X hx
  · exact Finset.sum_congr rfl hshift
  · simp

end BLMMRPrimitive.Flags
