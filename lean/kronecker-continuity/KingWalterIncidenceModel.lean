import KingWalterProjectiveIncidence
import KingWalterLocalModel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Explicit affine charts on finite-dimensional complex projective space
and the product charted space used for the incidence integration fiber. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace KingWalterExperiment
open Module KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerApplicationScope KroneckerOrdinarySingularEuler

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [FiniteDimensional ℂ H]

abbrev ProjectiveModel (H : Type) [AddCommGroup H] [Module ℂ H] :=
  Fin (finrank ℂ H - 1) → ℂ

def projectiveSplit (v : H) (f : Dual ℂ H) (hf : f v = 1) :
    H →ₗ[ℂ] ℂ × LinearMap.ker f :=
  f.prod
    { toFun := fun x => ⟨x - f x • v, by
        change f (x - f x • v) = 0
        rw [map_sub,map_smul,hf,smul_eq_mul,mul_one,sub_self]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change x+y-f (x+y) • v = (x-f x • v)+(y-f y • v)
        rw [map_add,add_smul]
        abel
      map_smul' := by
        intro c x
        apply Subtype.ext
        change c • x - f (c • x) • v = c • (x - f x • v)
        simp only [map_smul,smul_sub,smul_smul,smul_eq_mul] }

omit [FiniteDimensional ℂ H] in
theorem projectiveSplit_bijective (v : H) (f : Dual ℂ H) (hf : f v = 1) :
    Function.Bijective (projectiveSplit v f hf) := by
  constructor
  · intro x y h
    have h₁ : f x = f y := congrArg Prod.fst h
    have h₂ : x - f x • v = y - f y • v := congrArg (fun p => p.2.val) h
    rw [h₁] at h₂
    calc
      x = (x - f y • v) + f y • v := (sub_add_cancel _ _).symm
      _ = y := by rw [h₂,sub_add_cancel]
  · rintro ⟨c,k⟩
    have hk : f k.val = 0 := k.property
    refine ⟨c • v + k.val,Prod.ext ?_ ?_⟩
    · change f (c • v + k.val) = c
      rw [map_add,map_smul,hf,hk,smul_eq_mul,mul_one,add_zero]
    · apply Subtype.ext
      change (c • v + k.val) - f (c • v + k.val) • v = k.val
      rw [map_add,map_smul,hf,hk,smul_eq_mul,mul_one,add_zero]
      abel

theorem projective_split_at (v : H) (hv : v ≠ 0) :
    ∃ e : H ≃L[ℂ] ℂ × ProjectiveModel H, e v = (1,0) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let b := LinearEquiv.ofBijective (projectiveSplit v f hf) (projectiveSplit_bijective v f hf)
  have hd := b.finrank_eq
  rw [Module.finrank_prod,CommSemiring.finrank_self] at hd
  have hk : finrank ℂ (LinearMap.ker f) = finrank ℂ (ProjectiveModel H) := by
    simp [ProjectiveModel]
    omega
  let l : LinearMap.ker f ≃ₗ[ℂ] ProjectiveModel H := LinearEquiv.ofFinrankEq _ _ hk
  let e := (b.trans ((LinearEquiv.refl ℂ ℂ).prodCongr l)).toContinuousLinearEquiv
  have hb : b v = (1,0) := by
    apply Prod.ext
    · exact hf
    · apply Subtype.ext
      change v - f v • v = 0
      rw [hf,one_smul,sub_self]
  refine ⟨e,?_⟩
  change (b.trans ((LinearEquiv.refl ℂ ℂ).prodCongr l)) v = (1,0)
  rw [LinearEquiv.trans_apply,hb]
  exact Prod.ext rfl (map_zero l)

theorem projective_partial_chart (p : Projectivization ℂ H) :
    ∃ e : OpenPartialHomeomorph (Projectivization ℂ H) (ProjectiveModel H), p ∈ e.source := by
  obtain ⟨l,hl⟩ := projective_split_at p.rep p.rep_ne_zero
  let j := affineLine l
  have hj := affineLine_openEmbedding l
  let U : TopologicalSpace.Opens (Projectivization ℂ H) := ⟨Set.range j,hj.isOpen_range⟩
  have hp : p ∈ U := by
    refine ⟨0,?_⟩
    change affineLine l 0 = p
    rw [← p.mk_rep]
    apply (affineLine_iff l 0 p.rep p.rep_ne_zero).mpr
    rw [hl]
    simp
  let i := U.openPartialHomeomorphSubtypeCoe ⟨⟨p,hp⟩⟩
  let e : ProjectiveModel H ≃ₜ U := hj.isEmbedding.toHomeomorph
  let q := i.symm.transHomeomorph e.symm
  have hh : p ∈ i.target := by
    dsimp only [i]
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hp
  exact ⟨q,hh⟩

theorem projective_local_model :
    Nonempty (ChartedSpace (ProjectiveModel H) (Projectivization ℂ H)) := by
  choose c hc using (projective_partial_chart (H := H))
  exact ⟨{ atlas := Set.range c, chartAt := c, mem_chart_source := hc
           chart_mem_atlas := fun p => ⟨p,rfl⟩ }⟩

abbrev IncidenceModel (D : Datum) (n : ℕ) :=
  Model D × ProjectiveModel (Fin n → VertexSpace D)

abbrev IncidenceFiber (D : Datum) (n : ℕ) :=
  canonical D × Projectivization ℂ (Fin n → VertexSpace D)

@[instance_reducible]
def incidenceChartedSpace (D : Datum) (hz : Nonzero D) (n : ℕ) :
    ChartedSpace (IncidenceModel D n) (IncidenceFiber D n) := by
  let : ChartedSpace (Model D) (canonical D) := Classical.choice
    (quotient_local_model D hz (KroneckerScopedCanonicalGeometry.canonicalPresentation D))
  let : ChartedSpace (ProjectiveModel (Fin n → VertexSpace D))
      (Projectivization ℂ (Fin n → VertexSpace D)) :=
    Classical.choice (projective_local_model (H := Fin n → VertexSpace D))
  exact prodChartedSpace (Model D) (canonical D)
    (ProjectiveModel (Fin n → VertexSpace D)) (Projectivization ℂ (Fin n → VertexSpace D))

theorem incidenceModel_real_rank (D : Datum) (n : ℕ) :
    finrank ℝ (IncidenceModel D n) =
      2 * (modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1)) := by
  rw [finrank_real_of_complex,Module.finrank_prod]
  simp [Model, ProjectiveModel]

end KingWalterExperiment
