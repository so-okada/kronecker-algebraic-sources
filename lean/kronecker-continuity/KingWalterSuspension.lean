import KingWalterMayerVietoris
import KingWalterEuler

/-! Ordinary rational homology of a union of two contractible open sets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace KingWalterExperiment
open CategoryTheory Module KroneckerOrdinarySingularEuler KingDimcaExperiment
open DifferentialGeometry.Homology

theorem path_betti_zero (X : TopCat.{0}) [PathConnectedSpace X] : betti X 0 = 1 := by
  let e : Homology X 0 ≅ ModuleCat.of ℚ ℚ := asIso (X.singularHomology₀ε (ModuleCat.of ℚ ℚ))
  exact e.toLinearEquiv.finrank_eq.trans (finrank_self ℚ)

theorem contractible_betti (X : TopCat.{0}) [ContractibleSpace X] (n : ℕ) :
    betti X n = if n = 0 then 1 else 0 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact (betti_homotopyEquiv (X := X) (Y := TopCat.of Unit) e n).trans
    (betti_singleton (TopCat.of Unit) n)

theorem suspension_ranks (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    [ContractibleSpace U] [ContractibleSpace V]
    (hi : Admissible (TopCat.of (U ∩ V : Set X))) (n : ℕ) :
    betti X (n+1) + (if n = 0 then 2 else 0) =
      betti (TopCat.of (U ∩ V : Set X)) n + (if n = 0 then betti X 0 else 0) := by
  let Y := TopCat.of U
  let Z := TopCat.of V
  let I := TopCat.of (U ∩ V : Set X)
  have hu := contractible_admissible Y
  have hv := contractible_admissible Z
  have hx := admissible_of_two_open_cover X U V hU hV hcover hu hv hi
  let D (j : ℕ) : Homology I j →ₗ[ℚ] (Homology Y j × Homology Z j) :=
    singularMayerVietorisDifferenceMap rationalCoefficients X U V j
  let S (j : ℕ) : (Homology Y j × Homology Z j) →ₗ[ℚ] Homology X j :=
    singularMayerVietorisSumMap rationalCoefficients X U V j
  let C : Homology X (n+1) →ₗ[ℚ] Homology I n :=
    (singularMayerVietorisConnectingMap rationalCoefficients X U V hU hV hcover n).hom
  let : FiniteDimensional ℚ (Homology I n) := hi.1 n
  let : FiniteDimensional ℚ (Homology X (n+1)) := hx.1 (n+1)
  have b (j : ℕ) : (if j = 0 then 2 else 0) =
      finrank ℚ (LinearMap.range (D j)) + finrank ℚ (LinearMap.range (S j)) := by
    let : FiniteDimensional ℚ (Homology Y j) := hu.1 j
    let : FiniteDimensional ℚ (Homology Z j) := hv.1 j
    have he : betti Y j + betti Z j =
        finrank ℚ (LinearMap.range (D j)) + finrank ℚ (LinearMap.range (S j)) := by
      unfold betti
      rw [← Module.finrank_prod]
      exact exact_rank (D j) (S j)
        (singularMayerVietoris_exact_sum rationalCoefficients X U V hU hV hcover j)
    rw [contractible_betti Y, contractible_betti Z] at he
    split_ifs at he ⊢ <;> omega
  have bi : betti I n = finrank ℚ (LinearMap.range C) + finrank ℚ (LinearMap.range (D n)) :=
    exact_rank C (D n)
      (singularMayerVietoris_exact_difference rationalCoefficients X U V hU hV hcover n)
  have bx : betti X (n+1) =
      finrank ℚ (LinearMap.range (S (n+1))) + finrank ℚ (LinearMap.range C) :=
    exact_rank (S (n+1)) C
      (singularMayerVietoris_exact_connecting rationalCoefficients X U V hU hV hcover n)
  have hs : finrank ℚ (LinearMap.range (S 0)) = betti X 0 := by
    have hs0 : Function.Surjective (S 0) :=
      singularMayerVietorisSumMap_zero_surjective rationalCoefficients X U V hcover
    rw [LinearMap.range_eq_top.mpr hs0, finrank_top]
    rfl
  have bn := b n
  have bs := b (n+1)
  rw [bx, bi]
  cases n <;> simp only [Nat.succ_ne_zero, ite_false, ite_true] at bn bs ⊢ <;> omega

def SphereRanks (X : Type) [TopologicalSpace X] (r : ℕ) : Prop :=
  Admissible (TopCat.of X) ∧ ∀ n, betti (TopCat.of X) n =
    (if n = 0 then 1 else 0) + (if n = r then 1 else 0)

theorem sphereRanks_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} (e : X ≃ₜ Y) (h : SphereRanks Y r) : SphereRanks X r :=
  ⟨admissible_of_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e.toHomotopyEquiv h.1,
    fun n => (betti_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y)
      e.toHomotopyEquiv n).trans (h.2 n)⟩

end KingWalterExperiment
