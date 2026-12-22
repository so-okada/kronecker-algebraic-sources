import Mathlib
import KroneckerOrdinarySingularEuler

/-!
# Euler products from rational Betti numbers

The rank relation is an explicit hypothesis. Finite homological support
allows us to regroup the signed contributions by total degree.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler

def degreePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter (fun ij => ij.1 + ij.2 = n)

theorem mem_degreePairs {n : ℕ} {ij : ℕ × ℕ} :
    ij ∈ degreePairs n ↔ ij.1 + ij.2 = n := by
  rw [degreePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

def KunnethRanks (X Y Z : TopCat.{0}) : Prop :=
  ∀ n : ℕ, betti Z n = ∑ ij ∈ degreePairs n, betti X ij.1 * betti Y ij.2

private def signedBetti (X : TopCat.{0}) (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * (betti X n : ℤ)

private theorem euler_sum {X : TopCat.{0}} (hx : Admissible X) {s : Finset ℕ}
    (hs : ∀ n, betti X n ≠ 0 → n ∈ s) :
    ordinaryEuler X hx = ∑ n ∈ s, signedBetti X n := by
  unfold ordinaryEuler signedBetti
  apply finsum_eq_sum_of_support_subset
  intro n hn
  apply hs n
  intro hz
  exact hn (by simp [hz])

private theorem signed_convolution {X Y Z : TopCat.{0}} (h : KunnethRanks X Y Z)
    {s t : Finset ℕ} (hs : ∀ i, betti X i ≠ 0 → i ∈ s)
    (ht : ∀ j, betti Y j ≠ 0 → j ∈ t) (n : ℕ) :
    signedBetti Z n = ∑ ij ∈ s ×ˢ t,
      if ij.1 + ij.2 = n then signedBetti X ij.1 * signedBetti Y ij.2 else 0 := by
  have hsub : ((s ×ˢ t).filter fun ij => ij.1 + ij.2 = n) ⊆ degreePairs n := by
    intro ij hij
    exact mem_degreePairs.mpr (Finset.mem_filter.mp hij).2
  rw [signedBetti, h n, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter]
  calc
    _ = ∑ ij ∈ degreePairs n, signedBetti X ij.1 * signedBetti Y ij.2 := by
      refine Finset.sum_congr rfl ?_
      intro ij hij
      rw [Nat.cast_mul, ← mem_degreePairs.mp hij, pow_add]
      unfold signedBetti
      ring
    _ = _ := by
      symm
      refine Finset.sum_subset hsub ?_
      intro ij hij hmiss
      by_cases hi : betti X ij.1 = 0
      · simp [signedBetti, hi]
      by_cases hj : betti Y ij.2 = 0
      · simp [signedBetti, hj]
      exact (hmiss (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs _ hi, ht _ hj⟩,
        mem_degreePairs.mp hij⟩)).elim

theorem euler_product {X Y Z : TopCat.{0}} (hx : Admissible X) (hy : Admissible Y)
    (hz : Admissible Z) (h : KunnethRanks X Y Z) :
    ordinaryEuler Z hz = ordinaryEuler X hx * ordinaryEuler Y hy := by
  classical
  let s := hx.2.toFinset
  let t := hy.2.toFinset
  let u := hz.2.toFinset ∪ (s ×ˢ t).image (fun ij => ij.1 + ij.2)
  have hs : ∀ i, betti X i ≠ 0 → i ∈ s := fun _ hi => hx.2.mem_toFinset.mpr hi
  have ht : ∀ j, betti Y j ≠ 0 → j ∈ t := fun _ hj => hy.2.mem_toFinset.mpr hj
  have hu : ∀ n, betti Z n ≠ 0 → n ∈ u := fun _ hn =>
    Finset.mem_union.mpr (.inl (hz.2.mem_toFinset.mpr hn))
  rw [euler_sum hz hu, euler_sum hx hs, euler_sum hy ht]
  simp_rw [signed_convolution h hs ht]
  rw [Finset.sum_comm]
  calc
    _ = ∑ ij ∈ s ×ˢ t, signedBetti X ij.1 * signedBetti Y ij.2 := by
      refine Finset.sum_congr rfl ?_
      intro ij hij
      have hm : ij.1 + ij.2 ∈ u :=
        Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨ij, hij, rfl⟩))
      rw [Finset.sum_eq_single_of_mem _ hm]
      · simp
      · intro n _ hn
        simp [Ne.symm hn]
    _ = _ := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_product']

end BLMMRPrimitive.Flags
end
