import KroneckerPublishedModuli
import KroneckerCanonicalTitsNecessary
import Mathlib.Topology.Instances.Matrix

/-! Integral weights act on the canonical orbit quotient. A fixed orbit
gives an intertwiner, unique up to a common scalar for a stable object. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open KroneckerStableOrbitEuler KroneckerCanonicalStableOrbit
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Mat (D : Datum) := Family D.source D.target D.dimension ℂ
abbrev St (D : Datum) := StableFamily D.source D.target D.dimension D.weight
abbrev quotientMap (D : Datum) := project D.source D.target D.dimension D.weight
abbrev linear (D : Datum) (M : Mat D) :=
  toRepresentation D.source D.target D.dimension M

variable (D : Datum) (w : D.A → ℤ)

def scale (z : ℂˣ) (M : Mat D) : Mat D :=
  fun e => (z.val ^ w e) • M e

theorem scale_apply (z : ℂˣ) (M : Mat D) (e : D.A) (x : Space (D.dimension (D.source e))) :
    (linear D (scale D w z M)).arrow e x = z.val ^ w e • (linear D M).arrow e x := by
  simp [linear, toRepresentation, scale]

theorem scale_stable (z : ℂˣ) (M : St D) :
    Stable D.weight (linear D (scale D w z M.val)) := by
  refine ⟨M.property.1, ?_⟩
  intro U hn hp
  let W : Subrep (linear D M.val) := {
    space := U.space
    invariant := by
      intro e x hx
      have h := U.invariant e x hx
      rw [scale_apply] at h
      have h' := (U.space (D.target e)).smul_mem (z.val ^ w e)⁻¹ h
      rwa [inv_smul_smul₀ (zpow_ne_zero _ z.ne_zero)] at h' }
  exact M.property.2 W hn hp

def onStable (z : ℂˣ) (M : St D) : St D :=
  ⟨scale D w z M.val, scale_stable D w z M⟩

theorem onStable_mul (y z : ℂˣ) (M : St D) :
    onStable D w y (onStable D w z M) = onStable D w (y*z) M := by
  apply Subtype.ext
  funext e
  simp [onStable,scale,mul_zpow,smul_smul]

theorem onStable_one (M : St D) : onStable D w 1 M = M := by
  apply Subtype.ext
  funext e
  simp [onStable,scale]

theorem scale_gauge (z : ℂˣ) (g : Gauge D.dimension ℂ) (M : Mat D) :
    gauge D.source D.target D.dimension g (scale D w z M) =
      scale D w z (gauge D.source D.target D.dimension g M) := by
  funext e
  simp only [KroneckerRingQuiverFamilies.gauge, scale, Matrix.mul_smul, Matrix.smul_mul]

theorem scale_rel (z : ℂˣ) {M N : St D}
    (h : orbitRel D.source D.target D.dimension D.weight M N) :
    orbitRel D.source D.target D.dimension D.weight (onStable D w z M) (onStable D w z N) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g, (scale_gauge D w z g M.val).trans (congrArg (scale D w z) hg)⟩

def act (z : ℂˣ) : canonical D → canonical D :=
  Quotient.map (onStable D w z) (fun _ _ h => scale_rel D w z h)

theorem act_project (z : ℂˣ) (M : St D) :
    act D w z (quotientMap D M) = quotientMap D (onStable D w z M) := rfl

theorem act_one (x : canonical D) : act D w 1 x = x := by
  obtain ⟨M,rfl⟩ := project_surjective D.source D.target D.dimension D.weight x
  exact congrArg (quotientMap D) (onStable_one D w M)

theorem act_mul (y z : ℂˣ) (x : canonical D) :
    act D w y (act D w z x) = act D w (y*z) x := by
  obtain ⟨M,rfl⟩ := project_surjective D.source D.target D.dimension D.weight x
  exact congrArg (quotientMap D) (onStable_mul D w y z M)

theorem continuous_act (z : ℂˣ) : Continuous (act D w z) := by
  have hc : Continuous (onStable D w z) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun e =>
      ((continuous_apply e).comp continuous_subtypeVal).const_smul (z.val ^ w e)
  apply Continuous.quotient_lift
  exact (project_continuous D.source D.target D.dimension D.weight).comp hc

def actionHomeomorph (z : ℂˣ) : canonical D ≃ₜ canonical D where
  toFun := act D w z
  invFun := act D w z⁻¹
  left_inv x := by rw [act_mul, inv_mul_cancel, act_one]
  right_inv x := by rw [act_mul, mul_inv_cancel, act_one]
  continuous_toFun := continuous_act D w z
  continuous_invFun := continuous_act D w z⁻¹

def fixed : Set (canonical D) := {x | ∀ z : ℂˣ, act D w z x = x}

theorem fixed_iff (M : St D) :
    quotientMap D M ∈ fixed D w ↔
      ∀ z : ℂˣ, Nonempty (Iso (linear D M.val) (linear D (scale D w z M.val))) := by
  change (∀ z : ℂˣ, act D w z (quotientMap D M) = quotientMap D M) ↔ _
  refine forall_congr' (fun z => ?_)
  exact eq_comm.trans ((project_eq_iff D.source D.target D.dimension D.weight
    M (onStable D w z M)).trans (complex_orbit_iff_iso D.source D.target D.dimension
      M.val (scale D w z M.val)))

section
variable {V A : Type} {s t : A → V} {d : V → ℕ} {R : Representation s t d}

/-- Covariance at one element of the multiplicative group. -/
structure Covariant (R : Representation s t d) (w : A → ℤ) (q : ℂ) where
  g : ∀ v, Space (d v) ≃ₗ[ℂ] Space (d v)
  arrow : ∀ e x, g (t e) (R.arrow e x) = q ^ w e • R.arrow e (g (s e) x)

theorem covariant_unique [Fintype V] {θ : V → ℤ} {w : A → ℤ} {q : ℂ}
    (hR : Stable θ R) (hd : ∃ v, 0 < d v) (F G : Covariant R w q) :
    ∃ c : ℂ, ∀ v x, F.g v x = c • G.g v x := by
  let f : Morphism R R := {
    map v := (G.g v).symm.toLinearMap.comp (F.g v).toLinearMap
    commutes := by
      intro e x
      apply (G.g (t e)).injective
      change G.g _ ((G.g _).symm (F.g _ _)) = G.g _ (R.arrow e ((G.g _).symm (F.g _ x)))
      rw [LinearEquiv.apply_symm_apply, F.arrow, G.arrow, LinearEquiv.apply_symm_apply] }
  obtain ⟨c,hc⟩ := stable_endomorphism_scalar hR hd f
  refine ⟨c,fun v x => ?_⟩
  have he := LinearMap.congr_fun (hc v) x
  change (G.g v).symm (F.g v x) = c • x at he
  have hx := congrArg (G.g v) he
  rwa [LinearEquiv.apply_symm_apply, map_smul] at hx

end

theorem covariant_of_act_eq (M : St D) (z : ℂˣ)
    (h : act D w z (quotientMap D M) = quotientMap D M) :
    Nonempty (Covariant (linear D M.val) w z.val) := by
  have hg := (project_eq_iff D.source D.target D.dimension D.weight
    M (onStable D w z M)).mp h.symm
  obtain ⟨F⟩ := (complex_orbit_iff_iso D.source D.target D.dimension M.val
    (scale D w z M.val)).mp hg
  exact ⟨⟨F.map, fun e x => (F.commutes e x).trans (scale_apply D w z M.val e _)⟩⟩

end TorusLocalization
