import KroneckerBLMMRSmoothOrbit

/-! # Separation on a transverse subspace for linear orbit equations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BLMMRPrimitive.Flags.OrbitEquations
open Filter
open scoped Topology ContDiff

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X} (H : OrbitEquations V q) (a : D)

theorem splitting [FiniteDimensional ℂ E] :
    ∃ F : E →L[ℂ] V, ∀ v, H.tangent a.val (F (H.tangent a.val v)) = H.tangent a.val v := by
  obtain ⟨F,hF⟩ := KingWalterExperiment.linear_splitting (H.tangent a.val).toLinearMap
  exact ⟨LinearMap.toContinuousLinearMap F, hF⟩

variable (F : E →L[ℂ] V)
  (hF : ∀ v, H.tangent a.val (F (H.tangent a.val v)) = H.tangent a.val v)

def sliceSpace : Submodule ℂ E := LinearMap.ker ((H.tangent a.val).comp F).toLinearMap

include hF in
theorem normal_mem (v : E) : H.normal a.val F v ∈ H.sliceSpace a F := by
  change H.tangent a.val (F (v - H.tangent a.val (F v))) = 0
  rw [map_sub, map_sub, hF, sub_self]

include hF in
theorem separate :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, x ∈ H.sliceSpace a F → y ∈ H.sliceSpace a F →
      ∀ (hx : a.val + x ∈ D) (hy : a.val + y ∈ D),
        q ⟨a.val + x,hx⟩ = q ⟨a.val + y,hy⟩ → x = y := by
  let P := (H.tangent a.val).comp F
  let b (p : E × E) := ‖P‖ * ‖H.pair p‖ * ‖F‖
  have hc : Continuous b :=
    (continuous_const.mul H.pair.continuous.norm).mul continuous_const
  have ho : IsOpen {p | b p < 1} := isOpen_lt hc continuous_const
  have h0 : b (0,0) < 1 := by
    change b 0 < 1
    simp [b]
  obtain ⟨A,B,hA,hA0,hB,hB0,hp⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds h0)
  refine ⟨A ∩ B,hA.inter hB,⟨hA0,hB0⟩,?_⟩
  intro x hx y hy hpx hpy hdx hdy hi
  obtain ⟨f,hn,he⟩ := (H.same _ _).mp hi
  let k := H.tangent a.val f
  let L := H.pair (x,y)
  change H.pair (a.val + x,a.val + y) f = 0 at he
  rw [show (a.val + x,a.val + y) = (a.val,a.val) + (x,y) from rfl, map_add] at he
  change k + L f = 0 at he
  have hz : H.pair (a.val,a.val) (f - F k) = 0 := by
    change H.tangent a.val (f - F (H.tangent a.val f)) = 0
    rw [map_sub, hF, sub_self]
  obtain ⟨c,hc'⟩ := H.scalar a (f - F k) hz
  have hL : L (f - F k) = c • (x - y) := by
    rw [hc', map_smul]
    exact congrArg (fun z : E => c • z) (H.difference x y)
  have hP : P (L f) = P (L (F k)) := by
    have h := congrArg P hL
    change P x = 0 at hpx
    change P y = 0 at hpy
    rw [map_sub, map_sub, map_smul, map_sub, hpx, hpy, sub_zero, smul_zero] at h
    exact sub_eq_zero.mp h
  have hk : k = 0 := by
    apply KingWalterExperiment.strict_small_kernel P L F (hp ⟨hx.1,hy.2⟩) k
    have h := congrArg P he
    rw [map_add, map_zero, hP, show P k = k from hF f] at h
    exact h
  rw [hk, map_zero, sub_zero] at hc'
  have hne : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc'
    exact hn hc'
  rw [hk, zero_add] at he
  rw [hk, map_zero, sub_zero, he] at hL
  exact sub_eq_zero.mp ((smul_eq_zero.mp hL.symm).resolve_left hne)

end BLMMRPrimitive.Flags.OrbitEquations
end
