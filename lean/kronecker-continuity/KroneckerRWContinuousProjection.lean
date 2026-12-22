import KroneckerRWFixedOrbits
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Summing degree spaces defines a continuous bijection onto the fixed locus.
The map before passage to orbit spaces is linear in the arrow entries. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open KroneckerPublishedModuli KroneckerAbelianCover KroneckerFiniteQuiverHom
open KroneckerCanonicalStableOrbit KroneckerRingQuiverFamilies
open KroneckerFiniteSupportInducedQuiver
open scoped Matrix.Norms.Elementwise
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : TypedQuiver} [Fintype Q.V] [Fintype Q.A] {θ : Q.V → ℤ}
  {δ : Q.V → ℕ} {w : Q.A → ℤ} (i : Index Q w θ δ)

def coords := layout i.val δ i.property.2.1

def blocksOf (X : Mat (upstairsDatum i)) : Upstairs Q w i.val :=
  extendByZero (cover Q w) i.val (linear (upstairsDatum i) X)

omit [Fintype Q.V] in
theorem blocksOf_add (X Y : Mat (upstairsDatum i)) (e : (cover Q w).A) :
    (blocksOf i (X+Y)).arrow e = (blocksOf i X).arrow e + (blocksOf i Y).arrow e := by
  simp only [blocksOf, extendByZero, linear, toRepresentation]
  split <;> simp

omit [Fintype Q.V] in
theorem blocksOf_smul (c : ℂ) (X : Mat (upstairsDatum i)) (e : (cover Q w).A) :
    (blocksOf i (c • X)).arrow e = c • (blocksOf i X).arrow e := by
  simp only [blocksOf, extendByZero, linear, toRepresentation]
  split <;> simp

def collapseLinear : Mat (upstairsDatum i) →ₗ[ℂ] Mat (base Q θ δ) where
  toFun X := ofRepresentation Q.source Q.target δ (collapse (coords i) (blocksOf i X))
  map_add' X Y := by
    funext e
    have he : (collapse (coords i) (blocksOf i (X+Y))).arrow e =
        (collapse (coords i) (blocksOf i X)).arrow e +
          (collapse (coords i) (blocksOf i Y)).arrow e := by
      apply (projected (coords i) (blocksOf i X)).grading.on_parts (Q.source e)
      rintro n _ ⟨x,rfl⟩
      change (collapse _ _).arrow e ((coords i).embed _ n x) = (_ + _ : _ →ₗ[ℂ] _) ((coords i).embed (Q.source e) n x)
      rw [LinearMap.add_apply, collapse_arrow, collapse_arrow, collapse_arrow,
        blocksOf_add, LinearMap.add_apply,map_add]
    exact (congrArg LinearMap.toMatrix' he).trans (map_add _ _ _)
  map_smul' c X := by
    funext e
    have he : (collapse (coords i) (blocksOf i (c • X))).arrow e =
        c • (collapse (coords i) (blocksOf i X)).arrow e := by
      apply (projected (coords i) (blocksOf i X)).grading.on_parts (Q.source e)
      rintro n _ ⟨x,rfl⟩
      change (collapse _ _).arrow e ((coords i).embed _ n x) = (c • _ : _ →ₗ[ℂ] _) ((coords i).embed (Q.source e) n x)
      rw [LinearMap.smul_apply, collapse_arrow, collapse_arrow,
        blocksOf_smul, LinearMap.smul_apply, map_smul]
    exact (congrArg LinearMap.toMatrix' he).trans (map_smul _ _ _)

theorem continuous_forgetFamily : Continuous (forgetFamily i) := by
  apply Continuous.subtype_mk
  exact (collapseLinear i).continuous_of_finiteDimensional.comp continuous_subtypeVal

theorem continuous_forgetPoint : Continuous (forgetPoint i) := by
  apply Continuous.quotient_lift
  exact (project_continuous _ _ _ _).comp (continuous_forgetFamily i)

theorem continuous_toFixed : Continuous (toFixed Q w θ δ) := by
  apply continuous_sigma_iff.mpr
  intro j
  exact (continuous_forgetPoint j).subtype_mk (forget_fixed j)

end TorusLocalization
