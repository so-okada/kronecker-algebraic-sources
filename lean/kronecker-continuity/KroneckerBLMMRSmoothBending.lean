import KroneckerBLMMRSmoothConvex

/-!
# A neighbourhood of positive second variation

A fixed left inverse at the centre bounds the derivative below on
a neighbourhood. The acceleration term has a factor vanishing at the
centre. The estimates also apply in dimension zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace BLMMRPrimitive.Flags
open Filter
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem norm_lower {A B : E →L[ℝ] F} {G : F →L[ℝ] E}
    (h : ∀ v, G (A v) = v) (hs : ‖G‖ * ‖A-B‖ < 1/2) (v : E) :
    ‖v‖ ≤ (2 * ‖G‖) * ‖B v‖ := by
  have ht : ‖G ((A-B) v)‖ ≤ 1/2 * ‖v‖ := by
    calc
      _ ≤ ‖G‖ * ‖(A-B) v‖ := G.le_opNorm _
      _ ≤ ‖G‖ * (‖A-B‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((A-B).le_opNorm _) (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
  have he : G ((A-B) v) + G (B v) = v := by
    rw [sub_apply, map_sub, sub_add_cancel, h]
  have hl := norm_add_le (G ((A-B) v)) (G (B v))
  rw [he] at hl
  linarith only [ht,hl,G.le_opNorm (B v)]

private theorem second_estimate (A : E →L[ℝ] F) (H : E →L[ℝ] E →L[ℝ] F)
    (u : F) (v : E) (C : ℝ)
    (hl : ‖v‖ ≤ C * ‖A v‖) (h₂ : ‖u‖ * ‖H‖ * C ^ 2 < 1) :
    0 ≤ ⟪u,H v v⟫ + ⟪A v,A v⟫ := by
  have he : |⟪u,H v v⟫| ≤ ‖A v‖ ^ 2 := by
    calc
      _ ≤ ‖u‖ * ‖H v v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖H‖ * ‖v‖ * ‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact ((H v).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg _))
      _ = ‖u‖ * ‖H‖ * ‖v‖ ^ 2 := by ring
      _ ≤ ‖u‖ * ‖H‖ * (C * ‖A v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl 2) (by positivity)
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_of_le_one_left (sq_nonneg _) h₂.le
  rw [real_inner_self_eq_norm_sq]
  linarith only [(abs_le.mp he).1]

private theorem tiny {X : Type} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (h : ContinuousAt f x) {r : ℝ} (hr : f x < r) : ∀ᶠ y in 𝓝 x, f y < r :=
  h.eventually (gt_mem_nhds hr)

private theorem nearby_bounds {X U V W : Type} [TopologicalSpace X]
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f : X → U} {x : X} (hf : ContinuousAt f x) (hz : f x = 0)
    (g : ℝ) {A : X → V} {H : X → W} (ha : ContinuousAt A x) (hH : ContinuousAt H x) :
    ∀ᶠ y in 𝓝 x, g * ‖A x - A y‖ < 1/2 ∧ ‖f y‖ * ‖H y‖ * (2 * g) ^ 2 < 1 := by
  have hs : ContinuousAt (fun y => g * ‖A x - A y‖) x :=
    continuousAt_const.mul (continuousAt_const.sub ha).norm
  have ht : ContinuousAt (fun y => ‖f y‖ * ‖H y‖ * (2*g) ^ 2) x :=
    (hf.norm.mul hH.norm).mul continuousAt_const
  have h1 : g * ‖A x - A x‖ < 1/2 := by rw [sub_self,norm_zero,mul_zero]; norm_num
  have h2 : ‖f x‖ * ‖H x‖ * (2*g) ^ 2 < 1 := by rw [hz,norm_zero,zero_mul,zero_mul]; exact zero_lt_one
  exact (tiny hs h1).and (tiny ht h2)

theorem eventually_bending {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (hz : f x = 0)
    (G : F →L[ℝ] E) (hg : ∀ v, G (fderiv ℝ f x v) = v) :
    ∀ᶠ y in 𝓝 x, ∀ v, 0 ≤ bending f y v := by
  let A := fderiv ℝ f
  let H := fderiv ℝ A
  have hA : ContDiffAt ℝ 1 A x := hf.fderiv_right (by decide)
  have hd : ContDiffAt ℝ 0 H x := hA.fderiv_right (by decide)
  filter_upwards [nearby_bounds hf.continuousAt hz ‖G‖ hA.continuousAt hd.continuousAt]
    with y hy
  intro v
  exact second_estimate (A y) (H y) (f y) v (2 * ‖G‖)
    (norm_lower (A := A x) (B := A y) hg hy.1 v) hy.2

end BLMMRPrimitive.Flags
end
