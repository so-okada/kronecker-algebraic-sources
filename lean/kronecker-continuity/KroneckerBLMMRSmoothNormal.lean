import KroneckerBLMMRSmoothProjection
import KroneckerBLMMRSmoothChart
import Mathlib.LinearAlgebra.Projection

/-!
# Linear coordinates adapted to a subspace of the normal slice

The inverse on the slice extends linearly to the ambient space.
Therefore its composition with the analytic projection is analytic
on an open set of representatives.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BLMMRPrimitive.Flags
open Module Topology
open scoped ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] {D : Set E} {q : D → X} {a : D} {N : Submodule ℂ E}

theorem axis_basis (B : Submodule ℂ E) :
    ∃ (r n : ℕ) (e : Model r n ≃ₗ[ℂ] E), ∀ x, e x ∈ B ↔ x.2 = 0 := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl B
  let u := (finBasis ℂ B).equivFun.symm
  let v := (finBasis ℂ C).equivFun.symm
  let p := B.prodEquivOfIsCompl C hC
  let e := (u.prodCongr v).trans p
  refine ⟨finrank ℂ B,finrank ℂ C,e,?_⟩
  intro x
  have h : (p.symm (e x)).2 = 0 ↔ e x ∈ B :=
    Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero B C hC
  rw [← h, show p.symm (e x) = (u x.1,v x.2) from p.symm_apply_apply _]
  change v x.2 = 0 ↔ x.2 = 0
  exact ⟨fun h => v.injective (h.trans (map_zero v).symm),fun h => by rw [h,map_zero]⟩

theorem SliceProjection.coordinates (P : SliceProjection q a N)
    {r n : ℕ} (e : Model r n ≃ₗ[ℂ] N) :
    ∃ C : OrbitChart q (q a), C.r = r ∧ C.n = n ∧ C.patch = P.patch ∧
      ∀ y : C.domain, ∃ v : Model r n, C.lift y.val = a.val + (e v).val ∧
        (y.val.2 = 0 ↔ v.2 = 0) := by
  obtain ⟨L,hL⟩ := e.symm.toLinearMap.exists_extend
  let l := LinearMap.toContinuousLinearMap L
  let i := LinearMap.toContinuousLinearMap (N.subtype.comp e.toLinearMap)
  have inv (v : Model r n) : l (i v) = v :=
    (LinearMap.congr_fun hL (e v)).trans (e.symm_apply_apply v)
  let g : Model r n → E := fun v => a.val + i v
  have hg : ContDiff ℂ ω g := contDiff_const.add i.contDiff
  let U := g ⁻¹' P.patch
  have hu : IsOpen U := P.opened.preimage hg.continuous
  have h0 : g 0 = a.val := by simp [g]
  have hm : (0 : Model r n) ∈ U := (show g 0 ∈ P.patch by rw [h0]; exact P.centre)
  let C : OrbitChart q (q a) :=
    { r := r
      n := n
      domain := U
      opened := hu
      lift := g
      smooth := hg
      patch := P.patch
      isOpen_patch := P.opened
      sub := P.sub
      into := fun _ h => h
      read := l ∘ P.value
      analytic := fun z hz => l.contDiff.comp_contDiffAt z (P.smooth z hz)
      detects := by
        intro z hz y
        have h := P.detects z hz (i y.val) (e y.val).property y.property
        refine h.trans ?_
        constructor
        · intro h'
          exact (congrArg l h').trans (inv y.val)
        · intro h'
          let u : N := ⟨P.value z.val,P.normal z.val hz⟩
          have hu' : l (P.value z.val) = e.symm u := LinearMap.congr_fun hL u
          have hv : e.symm u = y.val := hu'.symm.trans h'
          exact congrArg Subtype.val ((e.symm_apply_eq.mp hv))
      through := ⟨⟨0,hm⟩,congrArg q (Subtype.ext h0)⟩ }
  exact ⟨C,rfl,rfl,rfl,fun y => ⟨y.val,rfl,Iff.rfl⟩⟩

end BLMMRPrimitive.Flags
end
