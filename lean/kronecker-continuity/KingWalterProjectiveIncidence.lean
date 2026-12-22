import KingWalterIncidence
import Mathlib.Topology.Algebra.Projectivization

/-! Open affine coordinates in the actual quotient topology on projective space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli
open scoped Topology

variable {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] (e : H ≃L[ℂ] ℂ × K)

theorem affineVector_ne (k : K) : e.symm (1,k) ≠ 0 := by
  intro h
  have he := congrArg e h
  rw [e.apply_symm_apply, map_zero] at he
  exact one_ne_zero (congrArg Prod.fst he : (1 : ℂ) = 0)

def affineLine (k : K) : Projectivization ℂ H :=
  Projectivization.mk ℂ (e.symm (1,k)) (affineVector_ne e k)

theorem affineLine_iff (k : K) (u : H) (hu : u ≠ 0) :
    affineLine e k = Projectivization.mk ℂ u hu ↔
      (e u).1 ≠ 0 ∧ (e u).1⁻¹ • (e u).2 = k := by
  rw [affineLine, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c,hc⟩
    have he := congrArg e hc
    rw [map_smul, e.apply_symm_apply] at he
    have h1 : c * (e u).1 = 1 := congrArg Prod.fst he
    have h2 : c • (e u).2 = k := congrArg Prod.snd he
    have hn : (e u).1 ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at h1
      exact zero_ne_one h1
    have hi : c = (e u).1⁻¹ := by
      calc
        c = c * ((e u).1 * (e u).1⁻¹) := by rw [mul_inv_cancel₀ hn,mul_one]
        _ = _ := by rw [← mul_assoc,h1,one_mul]
    exact ⟨hn,hi ▸ h2⟩
  · rintro ⟨hn,hk⟩
    refine ⟨(e u).1⁻¹,e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact Prod.ext (inv_mul_cancel₀ hn) hk

theorem affineLine_openEmbedding : Topology.IsOpenEmbedding (affineLine e) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact Projectivization.continuous_mk
      (e.symm.continuous.comp (continuous_const.prodMk continuous_id)) (affineVector_ne e)
  · intro k l h
    have hk := ((affineLine_iff e k _ (affineVector_ne e l)).mp h).2
    rw [e.apply_symm_apply] at hk
    simpa using hk.symm
  · intro U hU
    rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
    let A := fun u : {v : H // v ≠ 0} => (e u.val).1
    let B := fun u : {v : H // v ≠ 0} => (e u.val).2
    have ha : Continuous A := (e.continuous.comp continuous_subtypeVal).fst
    have hb : Continuous B := (e.continuous.comp continuous_subtypeVal).snd
    have he : Projectivization.mk' ℂ ⁻¹' (affineLine e '' U) =
        {u | A u ≠ 0 ∧ (A u)⁻¹ • B u ∈ U} := by
      apply Set.ext
      intro u
      constructor
      · rintro ⟨k,hk,he⟩
        obtain ⟨hn,hr⟩ := (affineLine_iff e k u.val u.property).mp he
        exact ⟨hn,hr.symm ▸ hk⟩
      · rintro ⟨hn,hr⟩
        exact ⟨_,hr,(affineLine_iff e _ u.val u.property).mpr ⟨hn,rfl⟩⟩
    rw [he, isOpen_iff_mem_nhds]
    rintro u ⟨hn,hu⟩
    have h₁ : {v | A v ≠ 0} ∈ 𝓝 u :=
      (isOpen_ne_fun ha continuous_const).mem_nhds hn
    have h₂ : ContinuousAt (fun v => (A v)⁻¹ • B v) u :=
      (ha.continuousAt.inv₀ hn).smul hb.continuousAt
    exact Filter.inter_mem h₁ (h₂.preimage_mem_nhds (hU.mem_nhds hu))

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {T : Y → Type} [∀ y, AddCommGroup (T y)] [∀ y, Module ℂ (T y)]

/-- The zero set in the product with the projective space of a fixed
stabilized source, tested on arbitrary representatives. -/
theorem projective_incidence_unique (x : Y) (b : ∀ y, H ≃ₗ[ℂ] VertexSpace D × T y) :
    ∃! p : Y × Projectivization ℂ H,
      incidenceEvaluation D hz P x p.1 (b p.1) p.2.rep = 0 := by
  let u := (b x).symm (vertexIdentity D,0)
  have hu : u ≠ 0 := by
    intro he
    have h := congrArg (b x) he
    unfold u at h
    rw [(b x).apply_symm_apply, map_zero] at h
    exact unit_vertex_ne D hz (congrArg Prod.fst h)
  let L := Projectivization.mk ℂ u hu
  refine ⟨(x,L),?_,?_⟩
  · obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
    refine (incidence_zero_iff D hz P x x (b x) L.rep L.rep_ne_zero).mpr ?_
    exact ⟨rfl,c.val,c.ne_zero,hc.symm⟩
  · rintro ⟨y,Q⟩ h
    obtain ⟨hxy,c,_,hc⟩ := (incidence_zero_iff D hz P x y (b y) Q.rep Q.rep_ne_zero).mp h
    subst y
    refine Prod.ext rfl ?_
    change Q = L
    exact Q.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' ℂ Q.rep u
      Q.rep_ne_zero hu).mpr ⟨c,hc.symm⟩)

end KingWalterExperiment
