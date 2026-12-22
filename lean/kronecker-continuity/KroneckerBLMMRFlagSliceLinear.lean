import KroneckerBLMMRFlagIdentity
import KingWalterSliceLinear

/-!
# The local slice equation for filtered arrows

Split the image of the orbit differential. The transverse component
and the change of basis have one quadratic interaction. Keeping the
arrow displacement as the first coordinate lets us apply the quadratic
inverse theorem of KingWalterSliceLinear to this interaction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R : Finset Label}

def tangent (M : Blocks m R R) : Changes R R →L[ℂ] Blocks m R R :=
  paired m R (M,M)

theorem tangent_splitting (M : Blocks m R R) :
    ∃ F : Blocks m R R →L[ℂ] Changes R R,
      ∀ v, tangent M (F (tangent M v)) = tangent M v := by
  obtain ⟨F,hF⟩ := KingWalterExperiment.linear_splitting (tangent M).toLinearMap
  exact ⟨LinearMap.toContinuousLinearMap F, hF⟩

def transverse (M : Blocks m R R) (F : Blocks m R R →L[ℂ] Changes R R) :
    Blocks m R R →L[ℂ] Blocks m R R :=
  ContinuousLinearMap.id ℂ (Blocks m R R) - (tangent M).comp F

private abbrev SlicePairs (m : ℕ) (R : Finset Label) := Blocks m R R × Blocks m R R

private def correction (M : Blocks m R R) (F : Blocks m R R →L[ℂ] Changes R R) :
    SlicePairs m R →L[ℂ] SlicePairs m R →L[ℂ] SlicePairs m R :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u : SlicePairs m R =>
        (0 : SlicePairs m R →L[ℂ] Blocks m R R).prod
          ((paired m R (transverse M F u.2, u.1)).comp
            (F.comp (ContinuousLinearMap.snd ℂ (Blocks m R R) (Blocks m R R))))
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        change ((0 : Blocks m R R), paired m R (transverse M F (u.2 + v.2), u.1 + v.1) (F w.2)) =
          ((0 : Blocks m R R), paired m R (transverse M F u.2, u.1) (F w.2)) +
          ((0 : Blocks m R R), paired m R (transverse M F v.2, v.1) (F w.2))
        rw [map_add, ← Prod.mk_add_mk, map_add, add_apply, Prod.mk_add_mk, add_zero]
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro w
        change ((0 : Blocks m R R), paired m R (transverse M F (c • u.2), c • u.1) (F w.2)) =
          c • ((0 : Blocks m R R), paired m R (transverse M F u.2, u.1) (F w.2))
        rw [map_smul]
        change ((0 : Blocks m R R), paired m R (c • (transverse M F u.2, u.1)) (F w.2)) = _
        rw [map_smul, smul_apply, Prod.smul_mk, smul_zero] }

theorem local_slice_equation (M : Blocks m R R) (F : Blocks m R R →L[ℂ] Changes R R) :
    ∃ (U : Set (Blocks m R R)) (z : Blocks m R R → Blocks m R R),
      IsOpen U ∧ 0 ∈ U ∧ ContinuousOn z U ∧ z 0 = 0 ∧
      ∀ x ∈ U, paired m R (M + transverse M F (z x), M + x) (unitChange R + F (z x)) = 0 := by
  obtain ⟨W,r,hw,hw0,hc,h0,he⟩ := KingWalterExperiment.quadratic_local_inverse (correction M F)
  let f : Blocks m R R → SlicePairs m R := fun x => (x,x)
  have hf : Continuous f := continuous_id.prodMk continuous_id
  let z := fun x => (r (f x)).2
  refine ⟨f ⁻¹' W, z, hw.preimage hf, hw0, (hc.comp hf.continuousOn (fun _ h => h)).snd,
    congrArg Prod.snd h0, ?_⟩
  intro x hx
  have h := he (f x) hx
  have h1 : (r (f x)).1 + 0 = x := congrArg Prod.fst h
  rw [add_zero] at h1
  have h2 : z x + paired m R (transverse M F (z x), (r (f x)).1) (F (z x)) = x :=
    congrArg Prod.snd h
  rw [h1] at h2
  rw [map_add, paired_unit]
  have h3 : (M + transverse M F (z x), M + x) =
      (M, M) + (transverse M F (z x), x) := rfl
  rw [h3, map_add, add_apply]
  change M + (z x - tangent M (F (z x))) - (M + x) +
    (tangent M (F (z x)) + paired m R (transverse M F (z x), x) (F (z x))) = 0
  calc
    _ = z x + paired m R (transverse M F (z x), x) (F (z x)) - x := by abel
    _ = 0 := sub_eq_zero.mpr h2

end BLMMRPrimitive.Flags
end
