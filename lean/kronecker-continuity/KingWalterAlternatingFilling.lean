import KingWalterProductFilling

/-! Alternating boundaries in a contractible first factor can be filled
without changing their projection to the fixed second factor. This is the
chain-level induction step for fixed fiber cycles over standard simplices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

def alternatingChain {Y : TopCat.{0}} {n k : ℕ}
    (z : Fin (k+1) → (ratChains Y).X n) : (ratChains Y).X n :=
  ∑ i, (-1 : ℤ)^i.val • z i

theorem alternatingChain_cycle {Y : TopCat.{0}} {n k : ℕ}
    (z : Fin (k+1) → (ratChains Y).X n)
    (hz : ∀ i, ((ratChains Y).sc n).g (z i) = 0) :
    ((ratChains Y).sc n).g (alternatingChain z) = 0 := by
  unfold alternatingChain
  rw [map_sum]
  simp only [map_zsmul, hz, smul_zero, Finset.sum_const_zero]

theorem alternating_zero_projection_fill (A X : TopCat.{0}) [ContractibleSpace A]
    (n k : ℕ) (z : Fin (k+1) → (ratChains (TopCat.of (A × X))).X n)
    (hz : ∀ i, ((ratChains (TopCat.of (A × X))).sc n).g (z i) = 0)
    (hp : ∀ i, (chainQ (productSecond A X)).f n (z i) = 0) :
    ∃ w : (ratChains (TopCat.of (A × X))).X (n+1),
      (ratChains (TopCat.of (A × X))).d (n+1) n w = alternatingChain z ∧
      (chainQ (productSecond A X)).f (n+1) w = 0 := by
  apply product_kernel_fill A X n (alternatingChain z) (alternatingChain_cycle z hz)
  unfold alternatingChain
  rw [map_sum]
  simp only [map_zsmul, hp, smul_zero, Finset.sum_const_zero]

theorem endpoint_kernel_fill (A X : TopCat.{0}) [ContractibleSpace A] (n : ℕ)
    (z₀ z₁ : (ratChains (TopCat.of (A × X))).X n)
    (h₀ : ((ratChains (TopCat.of (A × X))).sc n).g z₀ = 0)
    (h₁ : ((ratChains (TopCat.of (A × X))).sc n).g z₁ = 0)
    (hp : (chainQ (productSecond A X)).f n z₀ =
      (chainQ (productSecond A X)).f n z₁) :
    ∃ w : (ratChains (TopCat.of (A × X))).X (n+1),
      (ratChains (TopCat.of (A × X))).d (n+1) n w = z₁-z₀ ∧
      (chainQ (productSecond A X)).f (n+1) w = 0 := by
  apply product_kernel_fill A X n (z₁-z₀)
  · rw [map_sub,h₁,h₀,sub_zero]
  · rw [map_sub,hp,sub_self]

end KingWalterExperiment
