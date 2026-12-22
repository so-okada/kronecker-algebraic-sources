import KroneckerRWProjectorRigidity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Maps.Proper.Basic

/-! Compactify the tuple of degree projections by adding a common scalar
coordinate. The norm condition on degree zero records the normalization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerFiniteQuiverHom KroneckerPublishedModuli Module
open scoped Matrix.Norms.Elementwise
attribute [local instance] Classical.decEq Classical.propDecidable

def op (a b : ℕ) :
    Matrix (Fin b) (Fin a) ℂ →ₗ[ℂ] (Space a →L[ℂ] Space b) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap

theorem continuous_arrow {X : Type} [TopologicalSpace X] (D : Datum) {m : X → Mat D}
    (hm : Continuous m) (e : D.A) {u : X → Space (D.dimension (D.source e))}
    (hu : Continuous u) : Continuous (fun x => (linear D (m x)).arrow e (u x)) :=
  ((op _ _).continuous_of_finiteDimensional.comp ((continuous_apply e).comp hm)).clm_apply hu

namespace CompactProjection
variable (D : Datum) (I : Finset ℤ)
abbrev Parameter := ℂ × ∀ v : D.V, ↥I → (Space (D.dimension v) →L[ℂ] Space (D.dimension v))
abbrev UnitTuple := ↥(Metric.sphere (0 : Parameter D I) 1)

def read (p : UnitTuple D I) (v : D.V) (n : ℤ) :
    Space (D.dimension v) →L[ℂ] Space (D.dimension v) :=
  if h : n ∈ I then p.val.2 v ⟨n,h⟩ else 0

def entries (p : UnitTuple D I) (v : D.V) (n : ℤ) : End ℂ (Space (D.dimension v)) :=
  (read D I p v n).toLinearMap

theorem continuous_read (v : D.V) (n : ℤ) :
    Continuous (fun p => read D I p v n) := by
  unfold read
  by_cases h : n ∈ I
  · simp only [dite_eq_left h]
    exact (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_snd.comp continuous_subtypeVal))
  · simp only [dite_eq_right h]
    exact continuous_const

def Good (w : D.A → ℤ) (m : Mat D) (p : UnitTuple D I) : Prop :=
  ProjectorEquations (linear D m) w p.val.1 (entries D I p) ∧
  ∃ v, ‖p.val.1‖ ≤ ‖read D I p v 0‖

variable (w : D.A → ℤ) {m : Mat D} (G : Grading (linear D m) w)

def unscaled : Parameter D I :=
  (1, fun v j => LinearMap.toContinuousLinearMap (G.piece v j.val))

theorem has_good (hn : Normal G.vector) (hs : ∀ p ∈ G.vector.support, p.2 ∈ I) :
    ∃ p, Good D I w m p := by
  let u := unscaled D I w G
  have hu : u ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h : (1 : ℂ) = 0)
  let b := (‖u‖ : ℂ)⁻¹
  let p : UnitTuple D I := ⟨b • u, by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm hu⟩
  have hp : p.val.1 = b := mul_one _
  have he : entries D I p = fun v n => b • G.piece v n := by
    funext v n
    apply LinearMap.ext
    intro x
    unfold entries read
    by_cases h : n ∈ I
    · rw [dite_eq_left h]
      rfl
    · have ho : (v,n) ∉ G.vector.support := fun hv => h (hs _ hv)
      rw [dite_eq_right h, LinearMap.smul_apply, G.piece_outside v n ho, smul_zero]
      rfl
  refine ⟨p,?_,?_⟩
  · rw [hp,he]
    exact G.equations hn b
  · obtain ⟨v,x,hx,h0⟩ := G.part_witness hn
    refine ⟨v,?_⟩
    have hx' : read D I p v 0 x = b • x := by
      change entries D I p v 0 x = _
      rw [he,LinearMap.smul_apply,G.piece_id v 0 hx]
    have hl := (read D I p v 0).le_opNorm x
    rw [hx', norm_smul] at hl
    rw [hp]
    exact le_of_mul_le_mul_right hl (norm_pos_iff.mpr h0)

theorem good_spec (hR : Stable D.weight (linear D m)) (hn : Normal G.vector)
    (p : UnitTuple D I) (hp : Good D I w m p) :
    p.val.1 ≠ 0 ∧ ∀ v n, entries D I p v n = p.val.1 • G.piece v n := by
  have hb : p.val.1 ≠ 0 := by
    intro hz
    have he : p.val = 0 := by
      refine Prod.ext hz ?_
      funext v j
      apply ContinuousLinearMap.ext
      intro x
      have hh := LinearMap.congr_fun (hp.1.at_zero G hR hn hz v j.val) x
      change p.val.2 v j x = 0
      simpa only [entries, read, dite_eq_left j.property, LinearMap.zero_apply,
        ContinuousLinearMap.coe_coe] using hh
    have h := p.property
    rw [Metric.mem_sphere, he,dist_self] at h
    exact zero_ne_one h
  obtain ⟨v,hv⟩ := hp.2
  have h0 : entries D I p v 0 ≠ 0 := by
    intro he
    have hy : read D I p v 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      exact LinearMap.congr_fun he x
    rw [hy,norm_zero] at hv
    exact (norm_pos_iff.mpr hb).not_ge hv
  exact ⟨hb,hp.1.canonical G hR hn hb ⟨v,h0⟩⟩

end CompactProjection
end TorusLocalization
