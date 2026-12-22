import Mathlib
import KroneckerOrdinarySingularEuler

/-!
# Ordinary Euler characteristic of the empty space

The zeroth singular homology is an empty coproduct of rational modules.
The positive degrees vanish by total disconnectedness.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KroneckerOrdinarySingularEuler

variable (X : TopCat.{0}) [IsEmpty X]

theorem empty_homology (n : ℕ) : Subsingleton (Homology X n) := by
  have hz : IsZero (Homology X n) := by
    by_cases hn : n = 0
    · subst n
      refine IsZero.of_iso ?_
        (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat ℚ)
          (ModuleCat.of ℚ ℚ) X)
      rw [IsZero.iff_id_eq_zero]
      exact Sigma.hom_ext _ _ (fun i => isEmptyElim i)
    · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat ℚ) n (ModuleCat.of ℚ ℚ) X hn
  exact ModuleCat.isZero_iff_subsingleton.mp hz

theorem betti_empty (n : ℕ) : betti X n = 0 := by
  let := empty_homology X n
  exact Module.finrank_zero_of_subsingleton (R := ℚ) (M := Homology X n)

theorem empty_admissible : Admissible X := by
  constructor
  · intro n
    let := empty_homology X n
    infer_instance
  · apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
    intro n hn
    exact (hn (betti_empty X n)).elim

theorem euler_empty (h : Admissible X) : ordinaryEuler X h = 0 := by
  simp [ordinaryEuler, betti_empty]

end BLMMRPrimitive.Flags
