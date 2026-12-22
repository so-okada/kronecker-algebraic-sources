import KingWalterComplex

/-! Incidence of the stabilized commutation map with lines in a fixed vector space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies

variable {V W H : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]

/-- Lines described by nonzero generators, with equality as submodules. -/
def incidenceLine (u : H) : Submodule ℂ H := Submodule.span ℂ {u}

theorem incidenceLine_smul {u : H} {c : ℂ} (hc : c ≠ 0) :
    incidenceLine (c • u) = incidenceLine u := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    obtain rfl : w = c • u := hw
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u))
  · apply Submodule.span_le.mpr
    intro w hw
    change w = u at hw
    subst w
    have h : c • u ∈ incidenceLine (c • u) := Submodule.subset_span (Set.mem_singleton _)
    have hm := (incidenceLine (c • u)).smul_mem c⁻¹ h
    rw [inv_smul_smul₀ hc] at hm
    exact hm

/-- Evaluation on a homogeneous representative, after adding an identity summand. -/
def stabilizedEvaluation (A : V →ₗ[ℂ] W) {T : Type} [AddCommGroup T] [Module ℂ T]
    (e : H ≃ₗ[ℂ] V × T) (u : H) : W × T := (A (e u).1, (e u).2)

theorem stabilizedEvaluation_smul (A : V →ₗ[ℂ] W) {T : Type}
    [AddCommGroup T] [Module ℂ T] (e : H ≃ₗ[ℂ] V × T) (u : H) (c : ℂ) :
    stabilizedEvaluation A e (c • u) = c • stabilizedEvaluation A e u := by
  simp only [stabilizedEvaluation, map_smul, Prod.smul_fst, Prod.smul_snd]
  rfl

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {T : Type} [AddCommGroup T] [Module ℂ T]

def incidenceEvaluation (x y : Y) (e : H ≃ₗ[ℂ] VertexSpace D × T) (u : H) :=
  stabilizedEvaluation (matrixComplex D
    ((fiberRepresentative D hz P x).val, (fiberRepresentative D hz P y).val)) e u

theorem incidence_zero_iff (x y : Y) (e : H ≃ₗ[ℂ] VertexSpace D × T)
    (u : H) (hu : u ≠ 0) :
    incidenceEvaluation D hz P x y e u = 0 ↔
      x = y ∧ ∃ c : ℂ, c ≠ 0 ∧ u = c • e.symm (vertexIdentity D, 0) := by
  let M := fiberRepresentative D hz P x
  let N := fiberRepresentative D hz P y
  constructor
  · intro h
    have ha : matrixComplex D (M.val,N.val) (e u).1 = 0 := congrArg Prod.fst h
    have ht : (e u).2 = 0 := congrArg Prod.snd h
    have hv : (e u).1 ≠ 0 := by
      intro hv
      apply hu
      apply e.injective
      rw [map_zero]
      exact Prod.ext hv ht
    have hmn := (P.fibers M N).mpr (orbit_of_intertwiner D M N (e u).1 hv ha)
    have hxy := (fiberRepresentative_projects D hz P x).symm.trans
      (hmn.trans (fiberRepresentative_projects D hz P y))
    subst y
    obtain ⟨c,hc⟩ := kernel_scalar D hz M (e u).1 ha
    refine ⟨rfl,c,?_,?_⟩
    · intro hzero
      exact hv (hc.trans (by rw [hzero, zero_smul]))
    · apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact Prod.ext hc (ht.trans (smul_zero c).symm)
  · rintro ⟨hxy,c,_,hu'⟩
    subst y u
    unfold incidenceEvaluation
    rw [stabilizedEvaluation_smul]
    have hid : matrixComplex D (M.val,M.val) (vertexIdentity D) = 0 :=
      (complex_identity D M.val M.val).trans (sub_self _)
    change c • stabilizedEvaluation (matrixComplex D (M.val,M.val)) e
      (e.symm (vertexIdentity D,0)) = 0
    simp only [stabilizedEvaluation, e.apply_symm_apply, hid]
    exact smul_zero c

/-- For every choice of source coordinates the incidence locus on a fixed slice
is a singleton, including when the stable quotient is disconnected. -/
theorem incidence_singleton (x : Y) (e : Y → H ≃ₗ[ℂ] VertexSpace D × T) :
    {p : Y × Submodule ℂ H | ∃ u : H, u ≠ 0 ∧ incidenceLine u = p.2 ∧
      incidenceEvaluation D hz P x p.1 (e p.1) u = 0} =
    {(x, incidenceLine ((e x).symm (vertexIdentity D, 0)))} := by
  apply Set.ext
  rintro ⟨y,L⟩
  constructor
  · rintro ⟨u,hu,hL,h⟩
    obtain ⟨rfl,c,hc,he⟩ := (incidence_zero_iff D hz P x y (e y) u hu).mp h
    exact Prod.ext rfl (hL.symm.trans ((congrArg incidenceLine he).trans (incidenceLine_smul hc)))
  · intro hp
    change (y,L) = (x, incidenceLine ((e x).symm (vertexIdentity D,0))) at hp
    obtain ⟨hy,hL⟩ := Prod.mk.inj hp
    subst y L
    let u := (e x).symm (vertexIdentity D,0)
    have hu : u ≠ 0 := by
      intro he
      have h := congrArg (e x) he
      unfold u at h
      rw [(e x).apply_symm_apply, map_zero] at h
      exact unit_vertex_ne D hz (congrArg Prod.fst h)
    exact ⟨u,hu,rfl,(incidence_zero_iff D hz P x x (e x) u hu).mpr
      ⟨rfl,1,one_ne_zero,(one_smul ℂ u).symm⟩⟩

end KingWalterExperiment
