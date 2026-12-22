import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Convexity of a squared distance in new coordinates

Restrict the squared norm to a segment. The second derivative is
twice the sum of the squared speed and the inner product of position
and acceleration.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace BLMMRPrimitive.Flags
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def bending (f : E → F) (x v : E) : ℝ :=
  ⟪f x, fderiv ℝ (fderiv ℝ f) x v v⟫ + ⟪fderiv ℝ f x v, fderiv ℝ f x v⟫

theorem convex_norm_sq {f : E → F} {U : Set E} (hu : Convex ℝ U)
    (hf : ∀ z ∈ U, ContDiffAt ℝ 2 f z) (hp : ∀ z ∈ U, ∀ v, 0 ≤ bending f z v) :
    ConvexOn ℝ U (fun x => ‖f x‖ ^ 2) := by
  refine ⟨hu,?_⟩
  intro x hx y hy a b ha hb hab
  let l : ℝ → E := AffineMap.lineMap x y
  let v := y - x
  have hl (t : ℝ) : HasDerivAt l v t := AffineMap.hasDerivAt_lineMap
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ U := by
    rw [show l t = (1-t) • x + t • y from AffineMap.lineMap_apply_module _ _ _]
    exact hu hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ l) (fderiv ℝ f (l t) v) t :=
    ((hf _ (hmem t ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hl t)
  let d := fun t => fderiv ℝ f (l t) v
  have hd' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt d (fderiv ℝ (fderiv ℝ f) (l t) v v) t := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (l t) :=
      (hf _ (hmem t ht)).fderiv_right (by decide)
    have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hl t)
    simpa only [Function.comp_apply, map_zero, add_zero, d] using
      h2.clm_apply (hasDerivAt_const t v)
  have h : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => ‖f (l t)‖ ^ 2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (f' := fun t => 2 * ⟪f (l t),d t⟫) (f'' := fun t => 2 * bending f (l t) v)
    · exact fun t ht => (hd t ht).norm_sq.continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).norm_sq.hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact ((HasDerivAt.inner ℝ (hd t ht') (hd' t ht')).const_mul 2).hasDerivWithinAt
    · exact fun t ht => mul_nonneg (by norm_num) (hp _ (hmem t (interior_subset ht)) v)
  have hxy := h.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hb' : 1 - b = a := by linarith
  simpa [l, AffineMap.lineMap_apply_module, hb'] using hxy

end BLMMRPrimitive.Flags
end
