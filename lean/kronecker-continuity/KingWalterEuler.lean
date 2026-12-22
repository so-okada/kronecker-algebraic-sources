import KingDimcaProof
import FiniteGoodCoverHomology
import KroneckerCanonicalTitsNecessary
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! The ordinary rational Euler characteristic on the actual King–Dimca quotient. -/
noncomputable section
set_option autoImplicit false

namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits Function
open KroneckerOrdinarySingularEuler KroneckerScopedModuli KroneckerApplicationScope

/-- The full King–Dimca theorem supplies finite homology for each canonical orbit space. -/
theorem canonical_finite (D : Datum) : Admissible (canonical D) := by
  obtain ⟨R⟩ := KingDimcaExperiment.stable_quotient_realization D
  exact R.canonicalAdmissible

def canonicalEuler (D : Datum) : ℤ := ordinaryEuler (canonical D) (canonical_finite D)

theorem euler_eq (G : Geometry) (D : Datum) [Covered D] : canonicalEuler D = G.euler D :=
  G.euler_comparison D

/-- The component of any point contributes a nonzero vector in degree zero. -/
theorem betti_zero_pos (X : TopCat.{0}) (hX : Admissible X) (hx : Nonempty X) :
    0 < betti X 0 := by
  let e : Homology X 0 ≃ₗ[ℚ] (ZerothHomotopy X →₀ ℚ) := (TopCat.singularHomology₀Iso X (ModuleCat.of ℚ ℚ) ≪≫
    IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit (Discrete.functor (fun _ : ZerothHomotopy X => ModuleCat.of ℚ ℚ)))
      (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (ZerothHomotopy X))).toLinearEquiv
  let : Nonempty X := hx
  let : Nontrivial (Homology X 0) := e.symm.injective.nontrivial
  let : FiniteDimensional ℚ (Homology X 0) := hX.1 0
  exact Module.finrank_pos

theorem euler_ge_one_of_odd_vanishing (X : TopCat.{0}) (hX : Admissible X)
    (hx : Nonempty X) (hodd : ∀ n, Odd n → betti X n = 0) :
    1 ≤ ordinaryEuler X hX := by
  let f := fun n : ℕ => (-1 : ℤ)^n * (betti X n : ℤ)
  have hf : HasFiniteSupport f := by
    apply hX.2.subset
    intro n hn
    exact fun h => hn (by simp [f, h])
  have hp (n : ℕ) : 0 ≤ f n := by
    rcases Nat.even_or_odd n with h | h
    · simp [f, h.neg_one_pow]
    · simp [f, hodd n h]
  have hb : 1 ≤ f 0 := by
    have h := betti_zero_pos X hX hx
    simp only [f, pow_zero, one_mul]
    omega
  exact hb.trans (single_le_finsum 0 hf hp)

/-- The assertion for a presentation follows from the canonical computation by homeomorphism. -/
theorem positive_of_odd_vanishing (G : Geometry) (D : Datum) [Covered D]
    (hne : Nonempty (G.space D)) (hodd : ∀ n, Odd n → betti (canonical D) n = 0) :
    1 ≤ G.euler D := by
  rw [← euler_eq]
  exact euler_ge_one_of_odd_vanishing _ (canonical_finite D)
    (hne.map (G.comparison D).symm) hodd

/-- The rigid case for every covered datum, including arbitrary compatible cover dimensions. -/
theorem rigid_euler_one (G : Geometry) (D : Datum) [Covered D]
    (hne : Nonempty (G.space D))
    (hr : (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) <
      ∑ v, D.dimension v * D.dimension v) :
    G.euler D = 1 := by
  let : Nonempty (canonical D) := hne.map (G.comparison D).symm
  let : Subsingleton (canonical D) :=
    KroneckerStableOrbitEuler.stableOrbit_subsingleton D.source D.target D.dimension D.weight hr
  rw [← euler_eq]
  exact ordinaryEuler_singleton (canonical D)

end KingWalterExperiment
