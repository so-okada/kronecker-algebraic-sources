import KroneckerBLMMRFlagSliceLinear
import KroneckerBLMMRFlagStableIso
import KingWalterSliceUnique

/-!
# Uniqueness in the filtered slice

An isomorphism gives a nonzero element of the commutation kernel.
Split off its scalar part at the central stable point. The estimate
from KingWalterSliceUnique kills the remaining tangent component for
all pairs of sufficiently small transverse perturbations.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped Topology

variable {m : ℕ} {R : Finset Label} {θ : Parameter}

set_option maxHeartbeats 900000 in
private theorem slice_separation (hr : R.Nonempty) (M : Blocks m R R) (hM : θ.Stable M)
    (F : Blocks m R R →L[ℂ] Changes R R)
    (hF : ∀ v, tangent M (F (tangent M v)) = tangent M v)
    (x y : Blocks m R R) (hx : tangent M (F x) = 0) (hy : tangent M (F y) = 0)
    (hsmall : ‖(tangent M).comp F‖ * ‖paired m R (x,y)‖ * ‖F‖ < 1)
    (ha : θ.Stable (M + x)) (hb : θ.Stable (M + y))
    (hi : FilteredIso (M + x) (M + y)) : x = y := by
  obtain ⟨f, hn, hf⟩ := (stable_iso_iff_kernel hr ha hb).mp hi
  let k := tangent M f
  let P := (tangent M).comp F
  let L := paired m R (x,y)
  have he := (paired_eq_zero (M + x) (M + y) f).mpr hf
  rw [show (M + x, M + y) = (M,M) + (x,y) from rfl, map_add] at he
  change k + L f = 0 at he
  have hz : paired m R (M,M) (f - F k) = 0 := by
    change tangent M (f - F (tangent M f)) = 0
    rw [map_sub, hF, sub_self]
  obtain ⟨c, hc⟩ := paired_kernel_scalar hM (f - F k) hz
  have hL : L (f - F k) = c • (x - y) := by
    rw [hc, map_smul]
    exact congrArg (fun z : Blocks m R R => c • z) (paired_unit x y)
  have hP : P (L f) = P (L (F k)) := by
    have h := congrArg P hL
    have hx' : P x = 0 := hx
    have hy' : P y = 0 := hy
    rw [map_sub, map_sub, map_smul, map_sub, hx', hy', sub_zero, smul_zero] at h
    exact sub_eq_zero.mp h
  have hk : k = 0 := by
    apply KingWalterExperiment.strict_small_kernel P L F hsmall k
    have h := congrArg P he
    rw [map_add, map_zero, hP, show P k = k from hF f] at h
    exact h
  rw [hk, map_zero, sub_zero] at hc
  have hne : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc
    exact hn hc
  rw [hk, zero_add] at he
  rw [hk, map_zero, sub_zero, he] at hL
  exact sub_eq_zero.mp ((smul_eq_zero.mp hL.symm).resolve_left hne)

theorem slice_neighborhood (hr : R.Nonempty) (M : Blocks m R R) (hM : θ.Stable M)
    (F : Blocks m R R →L[ℂ] Changes R R)
    (hF : ∀ v, tangent M (F (tangent M v)) = tangent M v) :
    ∃ V : Set (Blocks m R R), IsOpen V ∧ 0 ∈ V ∧
      ∀ u v, transverse M F u ∈ V → transverse M F v ∈ V →
        θ.Stable (M + transverse M F u) → θ.Stable (M + transverse M F v) →
        FilteredIso (M + transverse M F u) (M + transverse M F v) →
        transverse M F u = transverse M F v := by
  let H (p : Blocks m R R × Blocks m R R) := ‖(tangent M).comp F‖ * ‖paired m R p‖ * ‖F‖
  have hc : Continuous H :=
    (continuous_const.mul (paired m R).continuous.norm).mul continuous_const
  have ho : IsOpen {p | H p < 1} := isOpen_lt hc continuous_const
  have h0 : H (0,0) < 1 := by
    change H 0 < 1
    simp [H]
  obtain ⟨A, B, ha, ha0, hb, hb0, hp⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds h0)
  have ht (u : Blocks m R R) : tangent M (F (transverse M F u)) = 0 := by
    change tangent M (F (u - tangent M (F u))) = 0
    rw [map_sub, map_sub, hF, sub_self]
  exact ⟨A ∩ B, ha.inter hb, ⟨ha0, hb0⟩, fun u v hu hv =>
    slice_separation hr M hM F hF _ _ (ht u) (ht v) (hp ⟨hu.1, hv.2⟩)⟩

end BLMMRPrimitive.Flags
end
