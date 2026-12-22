import KroneckerRWSpectralGrading
import Mathlib.Algebra.DirectSum.Module

/-! A grading gives actual vertex automorphisms for every scalar. Thus
a stable orbit fixed by the single scalar 2 is fixed by the full torus. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerFiniteQuiverHom Module
attribute [local instance] Classical.propDecidable
variable {V A : Type} {s t : A → V} {d : V → ℕ}
  {R : Representation s t d} {w : A → ℤ}

namespace Grading
variable (G : Grading R w)

theorem internal (v : V) : DirectSum.IsInternal (G.part v) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (G.independent v) (G.total v)

def coordinates (v : V) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap (G.part v)) (G.internal v)).symm

def diag (z : ℂˣ) (v : V) : End ℂ (Space (d v)) :=
  (DirectSum.toModule ℂ ℤ (Space (d v)) (fun n => (z.val ^ n) • (G.part v n).subtype)).comp
    (G.coordinates v).toLinearMap

theorem diag_part (z : ℂˣ) (v : V) (n : ℤ) {x : Space (d v)} (hx : x ∈ G.part v n) :
    G.diag z v x = z.val ^ n • x := by
  have he : G.coordinates v x =
      DirectSum.lof ℂ ℤ (fun i => ↥(G.part v i)) n ⟨x,hx⟩ := by
    apply (G.coordinates v).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (DirectSum.coeLinearMap_lof (G.part v) n ⟨x,hx⟩).symm
  unfold diag
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, DirectSum.toModule_lof]
  rfl

theorem on_parts {E : Type} [AddCommGroup E] [Module ℂ E] (v : V)
    (f g : Space (d v) →ₗ[ℂ] E)
    (h : ∀ n x, x ∈ G.part v n → f x = g x) : f = g := by
  have hk : ⊤ ≤ LinearMap.ker (f - g) := by
    rw [← G.total v]
    refine iSup_le fun n x hx => ?_
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h n x hx))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hk))

theorem diag_inv (z : ℂˣ) (v : V) :
    (G.diag z⁻¹ v).comp (G.diag z v) = LinearMap.id := by
  apply G.on_parts v
  intro n x hx
  rw [LinearMap.comp_apply, G.diag_part z v n hx, map_smul, G.diag_part z⁻¹ v n hx,
    smul_smul, ← mul_zpow, show z.val * (z⁻¹).val = 1 from z.val_inv, one_zpow,
    one_smul, LinearMap.id_apply]

def diagonal (z : ℂˣ) (v : V) : Space (d v) ≃ₗ[ℂ] Space (d v) where
  toLinearMap := G.diag z v
  invFun := G.diag z⁻¹ v
  left_inv x := LinearMap.congr_fun (G.diag_inv z v) x
  right_inv x := by
    have h := G.diag_inv z⁻¹ v
    rw [inv_inv] at h
    exact LinearMap.congr_fun h x

def covariant (z : ℂˣ) : Covariant R w z.val where
  g := G.diagonal z
  arrow e x := by
    have h : (G.diag z (t e)).comp (R.arrow e) =
        (z.val ^ w e) • ((R.arrow e).comp (G.diag z (s e))) := by
      apply G.on_parts (s e)
      intro n y hy
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          G.diag_part z _ _ (G.homogeneous e n y hy), G.diag_part z _ _ hy, map_smul,
          smul_smul, zpow_add₀ z.ne_zero, mul_comm]
    exact LinearMap.congr_fun h x

end Grading

open KroneckerPublishedModuli

theorem grading_fixed (D : Datum) (w : D.A → ℤ) (M : St D)
    (G : Grading (linear D M.val) w) : quotientMap D M ∈ fixed D w := by
  apply (fixed_iff D w M).mpr
  intro z
  exact ⟨⟨(G.covariant z).g, fun e x =>
    ((G.covariant z).arrow e x).trans (scale_apply D w z M.val e _).symm⟩⟩

theorem fixed_iff_graded (D : Datum) (w : D.A → ℤ) (M : St D)
    (hd : ∃ v, 0 < D.dimension v) :
    quotientMap D M ∈ fixed D w ↔ Nonempty (Grading (linear D M.val) w) :=
  ⟨fun h => fixed_grading D w M hd (h two), fun h => grading_fixed D w M h.some⟩

theorem fixed_iff_two (D : Datum) (w : D.A → ℤ) (hd : ∃ v, 0 < D.dimension v)
    (x : canonical D) : x ∈ fixed D w ↔ act D w two x = x := by
  obtain ⟨M,rfl⟩ := KroneckerCanonicalStableOrbit.project_surjective
    D.source D.target D.dimension D.weight x
  exact ⟨fun h => h two,
    fun h => (fixed_iff_graded D w M hd).mpr (fixed_grading D w M hd h)⟩

end TorusLocalization
