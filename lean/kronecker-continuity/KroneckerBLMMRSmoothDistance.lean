import KroneckerBLMMRSmoothBending
import KroneckerBLMMRSmoothChart
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Small balls in a transition chart

An analytic inverse germ gives a left inverse of the derivative.
After a real linear identification with a Euclidean space the squared
distance to the centre is convex throughout a sufficiently small ball
of the other chart.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace BLMMRPrimitive.Flags
open Filter Set Metric Module
open scoped Topology ContDiff

abbrev Euclid (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E))

def euclid (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] Euclid E :=
  ((finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ
    (Fin (finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv

theorem derivative_left {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : E → F} {g : F → E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (he : ∀ᶠ z in 𝓝 x, g (f z) = z) (v : E) :
    fderiv ℝ g (f x) (fderiv ℝ f x v) = v := by
  have h : HasFDerivAt (id : E → E) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    (hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq
      (show (id : E → E) =ᶠ[𝓝 x] g ∘ f from he.mono fun _ h => h.symm)
  exact congrArg (fun A : E →L[ℝ] E => A v) (h.unique (hasFDerivAt_id x))

theorem distance_convex {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {x : E} {f : E → F} {g : F → E} {U : Set E} (hu : U ∈ 𝓝 x)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x))
    (he : ∀ᶠ z in 𝓝 x, g (f z) = z) :
    ∃ B : Set E, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧
      ConvexOn ℝ B (fun z => ‖euclid F (f z - f x)‖ ^ 2) := by
  let e := euclid F
  let l : E → Euclid F := fun z => e (f z - f x)
  let r : Euclid F → E := fun w => g (e.symm w + f x)
  have hl : ContDiffAt ℝ 2 l x :=
    e.contDiff.comp_contDiffAt x (hf.sub contDiffAt_const)
  have h0 : l x = 0 := by simp [l]
  have hr : ContDiffAt ℝ 2 r (l x) := by
    have h : ContDiffAt ℝ 2 g (e.symm (l x) + f x) := by simpa [h0] using hg
    have h1 : ContDiffAt ℝ 2 (fun w => e.symm w + f x) (l x) :=
      e.symm.contDiff.contDiffAt.add contDiffAt_const
    exact h.comp (l x) h1
  have hinv : ∀ᶠ z in 𝓝 x, r (l z) = z := by
    filter_upwards [he] with z hz
    simpa only [r,l,ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel] using hz
  have hp := eventually_bending hl h0 (fderiv ℝ r (l x))
    (derivative_left (hl.differentiableAt (by decide)) (hr.differentiableAt (by decide)) hinv)
  have hU : ∀ᶠ z in 𝓝 x, z ∈ U := hu
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp ((hU.and hp).and (hl.eventually (by decide)))
  exact ⟨ball x ε,isOpen_ball,mem_ball_self hε, fun _ h => (hb h).1.1,
    convex_norm_sq (f := l) (convex_ball x ε) (fun _ h => (hb h).2) (fun _ h => (hb h).1.2)⟩

end BLMMRPrimitive.Flags
end
