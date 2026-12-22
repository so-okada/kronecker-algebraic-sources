import KroneckerRWDiagonalAction
import KroneckerCitedGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Normed.Ring.Units

/-! The compact circle has exactly the same fixed locus as the complex
torus. The action is jointly continuous for the quotient topology. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerPublishedModuli KroneckerCanonicalStableOrbit Topology

variable (D : Datum) (w : D.A → ℤ)

theorem continuous_action :
    Continuous (fun p : ℂˣ × canonical D => act D w p.1 p.2) := by
  have hs : Continuous (fun p : ℂˣ × St D => onStable D w p.1 p.2) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro e
    have h : Continuous (fun p : ℂˣ × St D => p.1.val ^ w e) := by
      exact (Units.continuous_val.comp continuous_fst).zpow₀ (w e)
        (fun p => Or.inl p.1.ne_zero)
    exact h.smul ((continuous_apply e).comp (continuous_subtypeVal.comp continuous_snd))
  have hq : IsOpenQuotientMap (Prod.map (id : ℂˣ → ℂˣ) (quotientMap D)) :=
    IsOpenQuotientMap.id.prodMap (KingDimcaExperiment.isOpenQuotientMap_project
      D.source D.target D.dimension D.weight)
  apply hq.isQuotientMap.continuous_iff.mpr
  exact (project_continuous _ _ _ _).comp hs

def rotate (z : Circle) := act D w (Circle.toUnits z)

theorem continuous_rotate :
    Continuous (fun p : Circle × canonical D => rotate D w p.1 p.2) := by
  have hu : Continuous Circle.toUnits := by
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    exact (continuous_subtypeVal : Continuous (fun z : Circle => (z : ℂ)))
  exact (continuous_action D w).comp ((hu.comp continuous_fst).prodMk continuous_snd)

theorem rotate_one (x : canonical D) : rotate D w 1 x = x := by
  rw [rotate,map_one,act_one]

theorem rotate_mul (z y : Circle) (x : canonical D) :
    rotate D w (z*y) x = rotate D w z (rotate D w y x) := by
  simp only [rotate,map_mul,act_mul]

def irrationalRotation := Circle.exp (Real.sqrt 2 * (2 * Real.pi))

theorem rotation_injective :
    Function.Injective (fun n : ℤ => (Circle.toUnits irrationalRotation).val ^ n) := by
  intro i j h
  have he : irrationalRotation ^ i = irrationalRotation ^ j := Subtype.ext h
  unfold irrationalRotation at he
  rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul] at he
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  by_contra hn
  apply (irrational_iff_ne_rational _).mp irrational_sqrt_two k (i-j) (sub_ne_zero.mpr hn)
  apply (eq_div_iff (by exact_mod_cast sub_ne_zero.mpr hn : ((i-j : ℤ) : ℝ) ≠ 0)).mpr
  apply mul_right_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  rw [Int.cast_sub]
  linarith only [hk]

theorem fixed_eq_circle (hd : ∃ v, 0 < D.dimension v) :
    fixed D w = {x | ∀ z : Circle, rotate D w z x = x} := by
  ext x
  refine ⟨fun h z => h (Circle.toUnits z), ?_⟩
  intro h
  obtain ⟨M,rfl⟩ := project_surjective D.source D.target D.dimension D.weight x
  obtain ⟨F⟩ := covariant_of_act_eq D w M (Circle.toUnits irrationalRotation)
    (h irrationalRotation)
  apply (fixed_iff_graded D w M hd).mpr
  exact Covariant.grading M.property hd (Circle.toUnits irrationalRotation).ne_zero
    rotation_injective F

theorem closed_fixed : IsClosed (fixed D w) := by
  let : T2Space (canonical D) := KingDimcaExperiment.stableOrbit_t2Space
    D.source D.target D.dimension D.weight
  rw [fixed,Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq (continuous_act D w z) continuous_id

end TorusLocalization
