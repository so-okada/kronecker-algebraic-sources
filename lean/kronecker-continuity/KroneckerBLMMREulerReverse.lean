import KingWalterMayerVietoris

/-!
# Admissibility of an open piece

For a two-set open cover, exactness at the sum of the homology groups
of the pieces transfers finite dimension and eventual vanishing from
the intersection and the ambient space to each piece.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler KingDimcaExperiment
open DifferentialGeometry.Homology

theorem admissible_open_piece (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hx : Admissible X) (hi : Admissible (TopCat.of (U ∩ V : Set X))) :
    Admissible (TopCat.of V) := by
  let Y := TopCat.of U
  let Z := TopCat.of V
  let I := TopCat.of (U ∩ V : Set X)
  let D (n : ℕ) : Homology I n →ₗ[ℚ] (Homology Y n × Homology Z n) :=
    singularMayerVietorisDifferenceMap rationalCoefficients X U V n
  let S (n : ℕ) : (Homology Y n × Homology Z n) →ₗ[ℚ] Homology X n :=
    singularMayerVietorisSumMap rationalCoefficients X U V n
  have he (n : ℕ) : Function.Exact (D n) (S n) :=
    singularMayerVietoris_exact_sum rationalCoefficients X U V hU hV hc n
  have hf (n : ℕ) : FiniteDimensional ℚ (Homology Z n) := by
    let : FiniteDimensional ℚ (Homology I n) := hi.1 n
    let : FiniteDimensional ℚ (Homology X n) := hx.1 n
    let : FiniteDimensional ℚ (Homology Y n × Homology Z n) :=
      finiteDimensional_of_exact (D n) (S n) (he n)
    exact FiniteDimensional.of_surjective
      (LinearMap.snd ℚ (Homology Y n) (Homology Z n)) (fun z => ⟨(0, z), rfl⟩)
  obtain ⟨bx, hbx⟩ := admissible_exists_homology_bound X hx
  obtain ⟨bi, hbi⟩ := admissible_exists_homology_bound I hi
  apply admissible_of_homology_bound Z hf (max bx bi)
  intro n hn
  let : Subsingleton (Homology X n) := hbx n (le_trans (le_max_left _ _) hn)
  let : Subsingleton (Homology I n) := hbi n (le_trans (le_max_right _ _) hn)
  have hz (z : Homology Z n) : z = 0 := by
    have hs : S n (0, z) = 0 := Subsingleton.elim _ _
    obtain ⟨u, hu⟩ := (he n (0, z)).mp hs
    have hu₀ : u = 0 := Subsingleton.elim _ _
    rw [hu₀, map_zero] at hu
    exact (congrArg Prod.snd hu).symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end BLMMRPrimitive.Flags
