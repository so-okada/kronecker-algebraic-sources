import KroneckerRWCircleAction
import KroneckerRWEulerOpen
import Mathlib.LinearAlgebra.Trace
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! One rotation has the full torus fixed set and acts by the identity
on ordinary rational singular homology. The alternating trace computation
does not assert a Lefschetz fixed-point formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open CategoryTheory AlgebraicTopology KroneckerPublishedModuli KroneckerCanonicalStableOrbit
open KroneckerOrdinarySingularEuler
variable (D : Datum) (w : D.A → ℤ)

def rotationMap : canonical D ⟶ canonical D := TopCat.ofHom
  ⟨rotate D w irrationalRotation, continuous_act _ _ _⟩

theorem fixed_eq_rotation (hd : ∃ v, 0 < D.dimension v) :
    fixed D w = {x | rotationMap D w x = x} := by
  ext x
  refine ⟨fun h => h (Circle.toUnits irrationalRotation), ?_⟩
  intro h
  obtain ⟨M,rfl⟩ := project_surjective D.source D.target D.dimension D.weight x
  obtain ⟨F⟩ := covariant_of_act_eq D w M (Circle.toUnits irrationalRotation) h
  apply (fixed_iff_graded D w M hd).mpr
  exact Covariant.grading M.property hd (Circle.toUnits irrationalRotation).ne_zero
    rotation_injective F

def rotationHomotopy : TopCat.Homotopy (𝟙 (canonical D)) (rotationMap D w) where
  toFun p := rotate D w (Circle.exp (p.1.val * (Real.sqrt 2 * (2 * Real.pi)))) p.2
  continuous_toFun := (continuous_rotate D w).comp
    ((Circle.exp.continuous.comp ((continuous_subtypeVal.comp continuous_fst).mul
      continuous_const)).prodMk continuous_snd)
  map_zero_left x := by
    change rotate D w (Circle.exp (0 * _)) x = x
    rw [zero_mul, Circle.exp_zero, rotate_one]
  map_one_left x := by
    change rotate D w (Circle.exp (1 * _)) x = rotate D w irrationalRotation x
    rw [one_mul]
    rfl

def rotationHomology (n : ℕ) : Homology (canonical D) n ⟶ Homology (canonical D) n :=
  ((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map (rotationMap D w)

theorem rotation_homology_id (n : ℕ) : rotationHomology D w n = 𝟙 _ := by
  let H := (singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)
  have he : H.map (𝟙 (canonical D)) = H.map (rotationMap D w) :=
    (rotationHomotopy D w).congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) n
  exact he.symm.trans (H.map_id _)

def rotationTrace : ℚ :=
  ∑ᶠ n : ℕ, (-1 : ℚ)^n * LinearMap.trace ℚ _ (rotationHomology D w n).hom

theorem rotation_trace (h : Admissible (canonical D)) :
    rotationTrace D w = (ordinaryEuler (canonical D) h : ℚ) := by
  have he := (Int.castRingHom ℚ).toAddMonoidHom.map_finsum (HasEuler.signed_support _ h)
  refine Eq.trans ?_ he.symm
  unfold rotationTrace
  congr 1
  funext n
  let : FiniteDimensional ℚ (Homology (canonical D) n) := h.1 n
  rw [rotation_homology_id]
  change (-1 : ℚ)^n * LinearMap.trace ℚ (Homology (canonical D) n) LinearMap.id =
    (((-1 : ℤ)^n * (betti (canonical D) n : ℤ) : ℤ) : ℚ)
  rw [LinearMap.trace_id]
  simp [betti]

end TorusLocalization
