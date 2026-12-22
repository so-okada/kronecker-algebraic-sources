import KingWalterFixedFrames
import KingWalterLineTwist

/-! An affine generator u of the tautological line identifies a twisted
target vector with its evaluation on u. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable {H K V X Z : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup V] [NormedSpace ℂ V]

def twistedFrame (u : H) (b : V →ₗ[ℂ] K) : V →ₗ[ℂ] (H →L[ℂ] K) where
  toFun v := ((rayCoefficient u).smulRight (b v)).toContinuousLinearMap
  map_add' v w := by
    apply ContinuousLinearMap.ext
    intro x
    change rayCoefficient u x • b (v + w) = rayCoefficient u x • b v + rayCoefficient u x • b w
    rw [map_add,smul_add]
  map_smul' c v := by
    apply ContinuousLinearMap.ext
    intro x
    change rayCoefficient u x • b (c • v) = c • rayCoefficient u x • b v
    rw [map_smul,smul_comm]

theorem twistedFrame_apply (u : H) (b : V →ₗ[ℂ] K) (v : V) (x : H) :
    twistedFrame u b v x = rayCoefficient u x • b v := rfl

theorem twistedFrame_eval {u : H} (hu : u ≠ 0) (b : V →ₗ[ℂ] K) (v : V) :
    twistedFrame u b v u = b v := by
  rw [twistedFrame_apply,rayCoefficient_self hu,one_smul]

theorem twistedFrame_fixed {P : Z → K →ₗ[ℂ] K} {z : Z} {b : V →ₗ[ℂ] K}
    (hb : fixedFrame (P z) b) {u : H} (hu : u ≠ 0) :
    fixedFrame (lineTwist P (z,Projectivization.mk ℂ u hu)) (twistedFrame u b) := by
  constructor
  · intro v w h
    have he := congrArg (fun A : H →L[ℂ] K => A u) h
    change twistedFrame u b v u = twistedFrame u b w u at he
    rw [twistedFrame_eval hu,twistedFrame_eval hu] at he
    exact hb.1 he
  · intro A
    constructor
    · intro h
      have he (x : H) : P z (A (rayCoefficient u x • u)) = A x :=
        congrArg (fun B : H →L[ℂ] K => B x) h
      have ha := he u
      rw [rayCoefficient_self hu,one_smul] at ha
      obtain ⟨v,hv⟩ := (hb.2 _).mp ha
      refine ⟨v,ContinuousLinearMap.ext fun x => ?_⟩
      have hx := he x
      rw [map_smul,map_smul,ha] at hx
      rw [twistedFrame_apply,hv,hx]
    · rintro ⟨v,rfl⟩
      apply ContinuousLinearMap.ext
      intro x
      have hv := (hb.2 _).mpr ⟨v,rfl⟩
      change P z (twistedFrame u b v (rayCoefficient u x • u)) = twistedFrame u b v x
      rw [map_smul,twistedFrame_eval hu,map_smul,hv,twistedFrame_apply]

theorem twistedFrame_continuous [TopologicalSpace X] (u : X → H) (hu : Continuous u)
    (hn : ∀ x, u x ≠ 0) (b : X → V →ₗ[ℂ] K) (hb : ∀ v, Continuous fun x => b x v)
    (v : V) : Continuous fun x => twistedFrame (u x) (b x) v := by
  rw [continuous_clm_apply]
  intro w
  have hg := (rayMetric H).continuous.comp hu
  have h (x : X) : inner ℂ (rayMetric H (u x)) (rayMetric H (u x)) ≠ 0 :=
    inner_self_ne_zero.mpr (frame_vector_ne (rayMetric H) (hn x))
  exact ((hg.inner (continuous_const (y := rayMetric H w))).div (hg.inner hg) h).smul (hb v)

theorem lineRestriction_in_frame {u : H} (hu : u ≠ 0)
    (A : H →ₗ[ℂ] K) (b : V →ₗ[ℂ] K) (v : V) (h : A u = b v) :
    lineRestriction A (Projectivization.mk ℂ u hu) = twistedFrame u b v := by
  apply ContinuousLinearMap.ext
  intro x
  change A (rayCoefficient u x • u) = rayCoefficient u x • b v
  rw [map_smul,h]

end KingWalterExperiment
