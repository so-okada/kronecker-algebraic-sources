import KroneckerReadableMain
import KroneckerReinekePresentedFamily
import KroneckerReinekeWeilProjection

/-! Supplementary comparisons for Theorem 1.1 (`thm:main`). The two analytic models
use homogeneous primes and complex scheme morphisms, respectively.
The proof uses the independent orbit-space theorem KroneckerReadableMain.theorem_1_1.
See ../REINEKE.md for the source and geometric scope. -/

namespace KroneckerReadableMain
open KroneckerManuscriptTarget

/-- Supplementary form of Theorem 1.1 for the analytic stable image, including positivity and
the nonemptiness criterion. -/
theorem theorem_1_1_analytic :
    AllMConclusion Reineke.King.family ∧
      PositiveEuler Reineke.King.family ∧ NonemptyDomain Reineke.King.family :=
  theorem_1_1_of_presentation Reineke.King.family Reineke.King.family_presentations

/-- Theorem 1.1 on the stable complex points of the semi-invariant Proj.
The family is analytic whenever a + b > 0. The transfer uses the positive
coprime dimensions of the manuscript. -/
theorem theorem_1_1_projPoints :
    AllMConclusion Reineke.ProjPoints.family ∧
      PositiveEuler Reineke.ProjPoints.family ∧ NonemptyDomain Reineke.ProjPoints.family :=
  theorem_1_1_of_presentation Reineke.ProjPoints.family Reineke.ProjPoints.family_presentations

end KroneckerReadableMain
