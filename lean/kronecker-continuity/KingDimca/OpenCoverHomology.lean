import HomotopyFiniteModel
import DifferentialGeometry.Topology.Homology.MayerVietorisExactness
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Finiteness.Prod

/-! Section 2.1. Finite rational homology for a union of two open subspaces
follows from finiteness for the two subspaces and their intersection.
The proof uses DifferentialGeometry.Topology.Homology.MayerVietorisExactness. -/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler

theorem finiteDimensional_of_exact {E F G : Type*}
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module ℚ E] [Module ℚ F] [Module ℚ G]
    [FiniteDimensional ℚ E] [FiniteDimensional ℚ G]
    (f : E →ₗ[ℚ] F) (g : F →ₗ[ℚ] G) (h : Function.Exact f g) :
    FiniteDimensional ℚ F := by
  have h' : Function.Exact (LinearMap.range f).subtype g.rangeRestrict :=
    h.linearMap_rangeRestrict
  apply Module.Finite.of_exact h'
  rintro ⟨y, x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

theorem admissible_exists_homology_bound (X : TopCat.{0}) (hX : Admissible X) :
    ∃ b : ℕ, ∀ n, b ≤ n → Subsingleton (Homology X n) := by
  classical
  let S := hX.2.toFinset
  refine ⟨S.sup id + 1, ?_⟩
  intro n hn
  let := hX.1 n
  apply (Module.finrank_zero_iff (R := ℚ)).mp
  change betti X n = 0
  by_contra h
  have hm : n ∈ S := hX.2.mem_toFinset.mpr h
  have hb : n ≤ S.sup id := Finset.le_sup (f := id) hm
  omega

theorem admissible_of_homology_bound (X : TopCat.{0})
    (hf : ∀ n, FiniteDimensional ℚ (Homology X n))
    (b : ℕ) (hb : ∀ n, b ≤ n → Subsingleton (Homology X n)) : Admissible X := by
  refine ⟨hf, (Finset.finite_toSet (Finset.range b)).subset ?_⟩
  intro n hn
  apply Finset.mem_range.mpr
  by_contra h
  let := hb n (Nat.le_of_not_gt h)
  exact hn (Module.finrank_zero_of_subsingleton (R := ℚ) (M := Homology X n))

/-- No quasi-isomorphism hypothesis is imposed on the caller: the imported
small-chain theorem proves the open-cover comparison used in this deduction. -/
theorem admissible_of_two_open_cover (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hu : Admissible (TopCat.of U)) (hv : Admissible (TopCat.of V))
    (hi : Admissible (TopCat.of (U ∩ V : Set X))) : Admissible X := by
  have hf : ∀ n, FiniteDimensional ℚ (Homology X n) := by
    intro n
    let : FiniteDimensional ℚ
        (((TopCat.toSSet.obj (TopCat.of U)).chainComplex rationalCoefficients).homology n) := hu.1 n
    let : FiniteDimensional ℚ
        (((TopCat.toSSet.obj (TopCat.of V)).chainComplex rationalCoefficients).homology n) := hv.1 n
    cases n with
    | zero =>
      exact FiniteDimensional.of_surjective
        (DifferentialGeometry.Homology.singularMayerVietorisSumMap
          rationalCoefficients X U V 0)
        (DifferentialGeometry.Homology.singularMayerVietorisSumMap_zero_surjective
          rationalCoefficients X U V hcover)
    | succ n =>
      let : FiniteDimensional ℚ
          (((TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X))).chainComplex
            rationalCoefficients).homology n) := hi.1 n
      exact finiteDimensional_of_exact
        (DifferentialGeometry.Homology.singularMayerVietorisSumMap
          rationalCoefficients X U V (n + 1))
        (DifferentialGeometry.Homology.singularMayerVietorisConnectingMap
          rationalCoefficients X U V hU hV hcover n).hom
        (DifferentialGeometry.Homology.singularMayerVietoris_exact_connecting
          rationalCoefficients X U V hU hV hcover n)
  obtain ⟨bu, hbu⟩ := admissible_exists_homology_bound _ hu
  obtain ⟨bv, hbv⟩ := admissible_exists_homology_bound _ hv
  obtain ⟨bi, hbi⟩ := admissible_exists_homology_bound _ hi
  apply admissible_of_homology_bound X hf (max (max bu bv) bi + 1)
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    let : Subsingleton
        (((TopCat.toSSet.obj (TopCat.of U)).chainComplex rationalCoefficients).homology (n + 1)) :=
      hbu (n + 1) (by omega)
    let : Subsingleton
        (((TopCat.toSSet.obj (TopCat.of V)).chainComplex rationalCoefficients).homology (n + 1)) :=
      hbv (n + 1) (by omega)
    let : Subsingleton
        (((TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X))).chainComplex
          rationalCoefficients).homology n) := hbi n (by omega)
    have hex := DifferentialGeometry.Homology.singularMayerVietoris_exact_connecting
      rationalCoefficients X U V hU hV hcover n
    have hz : ∀ x : Homology X (n + 1), x = 0 := by
      intro x
      have hd : DifferentialGeometry.Homology.singularMayerVietorisConnectingMap
          rationalCoefficients X U V hU hV hcover n x = 0 := Subsingleton.elim _ _
      obtain ⟨z, hz⟩ := (hex x).mp hd
      have hzero : z = 0 := Subsingleton.elim _ _
      rw [hzero, map_zero] at hz
      exact hz.symm
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.admissible_of_two_open_cover
