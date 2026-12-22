import KingWalterRayProjection

/-! Compactness and separation of the actual projective parameter space,
using the norm sphere and the tautological projection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

theorem projective_compact : CompactSpace (Projectivization ℂ H) := by
  let : ProperSpace H := FiniteDimensional.proper ℂ H
  let S := Metric.sphere (0 : H) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hn (v : S) : v.val ≠ 0 := by
    intro h
    have he : dist v.val 0 = 1 := v.property
    rw [h,dist_self] at he
    exact zero_ne_one he
  let f := fun v : S => Projectivization.mk ℂ v.val (hn v)
  have hf : Continuous f := Projectivization.continuous_mk continuous_subtypeVal hn
  have hs : Function.Surjective f := by
    intro L
    let u := L.rep
    have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr L.rep_ne_zero
    let c : ℂ := (‖u‖ : ℂ)⁻¹
    have hc : ‖c • u‖ = 1 := by
      rw [norm_smul]
      unfold c
      rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg u),inv_mul_cancel₀ hu]
    have hv : c • u ∈ S := by
      change dist (c • u) 0 = 1
      rw [dist_zero_right,hc]
    refine ⟨⟨c • u,hv⟩,?_⟩
    exact ((Projectivization.mk_eq_mk_iff' ℂ (c • u) u (hn ⟨_,hv⟩)
      L.rep_ne_zero).mpr ⟨c,rfl⟩).trans L.mk_rep
  exact hs.compactSpace hf

theorem projective_separated : T2Space (Projectivization ℂ H) := by
  constructor
  intro x y h
  let f := fun z : Projectivization ℂ H => rayProjection z x.rep
  have hf : Continuous f :=
    rayProjection_family.1.comp (continuous_id.prodMk continuous_const)
  have he : f x ≠ f y := by
    intro he
    have hxy : rayCoefficient y.rep x.rep • y.rep = x.rep :=
      (rayProjection_apply y x.rep).symm.trans (he.symm.trans (rayProjection_rep x))
    exact h (x.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' ℂ x.rep y.rep
      x.rep_ne_zero y.rep_ne_zero).mpr ⟨_,hxy⟩).trans y.mk_rep))
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation he
  exact ⟨f ⁻¹' U,f ⁻¹' V,hu.preimage hf,hv.preimage hf,hx,hy,
    Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha hb⟩

end KingWalterExperiment
