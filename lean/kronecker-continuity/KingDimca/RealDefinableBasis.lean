import RealPolynomialComplex
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

/-!
The ordinary product topology on real coordinate spaces has a basis of
first-order definable sets. Strict polynomial inequalities are expressed by
nonzero squares, using real square roots in the proof of equivalence.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set TopologicalSpace RealPolynomialComplex
open scoped KingDimcaExperiment Classical

variable {σ : Type}

/-- Strict positivity can be expressed using one existential real variable. -/
theorem polynomial_pos_definable (p : MvPolynomial σ ℝ) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
      {x : σ → ℝ | 0 < MvPolynomial.eval x p} := by
  let z : MvPolynomial (σ ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  let q : MvPolynomial (σ ⊕ Unit) ℝ := MvPolynomial.rename Sum.inl p - z ^ 2
  have h := ((polynomial_zero_definable q).inter
    (polynomial_zero_definable z).compl).exists_of_finite
  have heq : {x : σ → ℝ | 0 < MvPolynomial.eval x p} =
      {x | ∃ u : Unit → ℝ, Sum.elim x u ∈
        {v | MvPolynomial.eval v q = 0} ∩ {v | MvPolynomial.eval v z = 0}ᶜ} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    simp only [q, z, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
    constructor
    · intro hp
      refine ⟨fun _ => Real.sqrt (MvPolynomial.eval x p),
        (Real.sq_sqrt hp.le).symm, ?_⟩
      exact ne_of_gt (Real.sqrt_pos.mpr hp)
    · rintro ⟨u, hu, hn⟩
      rw [hu]
      exact sq_pos_of_ne_zero hn
  rw [heq]
  exact h

theorem coordinate_interval_definable (i : σ) (a b : ℝ) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring {x : σ → ℝ | x i ∈ Ioo a b} := by
  have h := (polynomial_pos_definable (MvPolynomial.X i - MvPolynomial.C a)).inter
    (polynomial_pos_definable (MvPolynomial.C b - MvPolynomial.X i))
  change (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
    ({x : σ → ℝ | a < x i} ∩ {x : σ → ℝ | x i < b})
  simpa only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_pos] using h

def realRationalIntervalBasis : Set (Set ℝ) :=
  ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) b}

def realCoordinateBasis (σ : Type) : Set (Set (σ → ℝ)) :=
  {S | ∃ (U : σ → Set ℝ) (F : Finset σ),
    (∀ i ∈ F, U i ∈ realRationalIntervalBasis) ∧ S = (F : Set σ).pi U}

theorem isTopologicalBasis_realCoordinateBasis : IsTopologicalBasis (realCoordinateBasis σ) :=
  isTopologicalBasis_pi (fun _ => Real.isTopologicalBasis_Ioo_rat)

/-- Every ordinary basis box is definable, with only finitely many coordinate constraints. -/
theorem realCoordinateBasis_definable {S : Set (σ → ℝ)}
    (hS : S ∈ realCoordinateBasis σ) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring S := by
  obtain ⟨U, F, hU, rfl⟩ := hS
  have heq : (F : Set σ).pi U = ⋂ i : F, {x : σ → ℝ | x i.val ∈ U i.val} := by
    ext x
    simp [Set.mem_pi]
  rw [heq]
  apply Set.definable_iInter_of_finite
  intro i
  obtain ⟨a, b, _, hab⟩ : ∃ a b : ℚ, ∃ _ : a < b, U i.val = Ioo (a : ℝ) b := by
    simpa only [realRationalIntervalBasis, Set.mem_iUnion, Set.mem_singleton_iff] using hU i i.property
  rw [hab]
  exact coordinate_interval_definable i.val a b

end KingDimcaExperiment

#print axioms KingDimcaExperiment.polynomial_pos_definable
#print axioms KingDimcaExperiment.isTopologicalBasis_realCoordinateBasis
#print axioms KingDimcaExperiment.realCoordinateBasis_definable
