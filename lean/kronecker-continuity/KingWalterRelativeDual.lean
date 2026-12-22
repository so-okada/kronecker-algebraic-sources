import KingWalterSingularDual
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Over the rationals a class restricting to zero has a cochain representative
vanishing on the subcomplex. The proof takes place on the module homology
objects used to define ordinary Euler characteristic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KingWalterExperiment
open CategoryTheory Module

theorem factor_dual {E F : Type} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] (k : E →ₗ[ℚ] F) (a : Dual ℚ E)
    (ha : LinearMap.ker k ≤ LinearMap.ker a) :
    ∃ b : Dual ℚ F, ∀ x, b (k x) = a x := by
  let e := k.quotKerEquivRange
  let c := (LinearMap.ker k).liftQ a ha
  obtain ⟨b,hb⟩ := LinearMap.exists_extend (c.comp e.symm.toLinearMap)
  refine ⟨b,fun x => ?_⟩
  have h := DFunLike.congr_fun hb (e (Submodule.Quotient.mk x))
  change b (k x) = c (e.symm (e (Submodule.Quotient.mk x))) at h
  rw [e.symm_apply_apply] at h
  exact h

variable {S T : ShortComplex (ModuleCat.{0} ℚ)}

def RepresentsDual (S : ShortComplex (ModuleCat.{0} ℚ)) (a : Dual ℚ S.homology)
    (c : Dual ℚ S.X₂) : Prop :=
  ∀ z : S.cycles, c (S.iCycles z) = a (S.homologyπ z)

theorem cycle_exists (S : ShortComplex (ModuleCat.{0} ℚ)) (x : S.X₂) (h : S.g x = 0) :
    ∃ z : S.cycles, S.iCycles z = x := by
  let u : LinearMap.ker S.g.hom := ⟨x,h⟩
  exact ⟨S.moduleCatCyclesIso.inv u,
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_iCycles) u⟩

theorem relative_representative (φ : S ⟶ T) (hi : Function.Injective φ.τ₃)
    (a : Dual ℚ T.homology) (ha : ∀ v, a (ShortComplex.homologyMap φ v) = 0) :
    ∃ c : Dual ℚ T.X₂, RepresentsDual T a c ∧ ∀ w, c (φ.τ₂ w) = 0 := by
  let W := LinearMap.range φ.τ₂.hom
  let k := W.mkQ.comp T.iCycles.hom
  have h : LinearMap.ker k ≤ LinearMap.ker (a.comp T.homologyπ.hom) := by
    intro z hz
    have hz' : W.mkQ (T.iCycles z) = 0 := hz
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero W).mp hz'
    change φ.τ₂ x = T.iCycles z at hx
    have hh : S.g x = 0 := by
      apply hi
      have h1 : φ.τ₃ (S.g x) = T.g (φ.τ₂ x) :=
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom φ.comm₂₃.symm) x
      have h2 : T.g (T.iCycles z) = 0 :=
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom T.iCycles_g) z
      rw [h1,hx,h2,map_zero]
    obtain ⟨y,rfl⟩ := cycle_exists S x hh
    have hy : ShortComplex.cyclesMap φ y = z := by
      apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
      exact (show T.iCycles (ShortComplex.cyclesMap φ y) = φ.τ₂ (S.iCycles y) from
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i φ)) y).trans hx
    have he : ShortComplex.homologyMap φ (S.homologyπ y) =
        T.homologyπ (ShortComplex.cyclesMap φ y) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.homologyπ_naturality φ)) y
    change a (T.homologyπ z) = 0
    rw [← hy,← he,ha]
  obtain ⟨b,hb⟩ := factor_dual k _ h
  refine ⟨b.comp W.mkQ,hb,fun w => ?_⟩
  change b (W.mkQ (φ.τ₂ w)) = 0
  rw [show W.mkQ (φ.τ₂ w) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr ⟨w,rfl⟩,map_zero]

end KingWalterExperiment
