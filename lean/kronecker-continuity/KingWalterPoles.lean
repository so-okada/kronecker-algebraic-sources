import KingWalterCoreStabilization
import KingWalterDiagonalNeighborhood
import KingWalterSingularSupports

/-! The punctured sum with a real line, its two pole sections, and
the difference of their pullbacks on rational singular duals. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory
open scoped Topology unitInterval

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

def scaledVector (p : ℂ × A.TotalSpace) : A.TotalSpace :=
  ⟨p.2.1,p.1 • (p.2.2 : V)⟩

theorem scaledVector_continuous : Continuous (scaledVector A) := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := A.indexAt p.2.1
  have hp : p.2 ∈ (A.localTriv i).source :=
    (A.mem_localTriv_source i _).mpr (A.mem_baseSet_at _)
  have hn := (A.localTriv i).open_source.mem_nhds hp
  have ht : scaledVector A ⁻¹' (A.localTriv i).source ∈ 𝓝 p := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds hn] with q hq
    exact (A.mem_localTriv_source i _).mpr ((A.mem_localTriv_source i _).mp hq)
  apply ((A.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
  have hs : ContinuousAt (@Prod.snd ℂ A.TotalSpace) p := continuousAt_snd
  have h := ((A.localTriv i).continuousOn.continuousAt hn).comp hs
  have hc : ContinuousAt (fun q : ℂ × A.TotalSpace =>
      (q.2.1,q.1 • ((A.localTriv i) q.2).2)) p :=
    (A.continuous_proj.comp continuous_snd).continuousAt.prodMk (continuousAt_fst.smul h.snd)
  apply hc.congr
  filter_upwards with q
  exact Prod.ext rfl (map_smul (A.coordChange (A.indexAt q.2.1) i q.2.1) q.1
    (q.2.2 : V)).symm

def coreZero (x : Z) : A.TotalSpace := ⟨x,(0 : V)⟩

theorem coreZero_continuous : Continuous (coreZero A) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := A.indexAt x
  have ht : coreZero A ⁻¹' (A.localTriv i).source ∈ 𝓝 x := by
    filter_upwards [(A.isOpen_baseSet i).mem_nhds (A.mem_baseSet_at x)] with y hy
    exact (A.mem_localTriv_source i _).mpr hy
  apply ((A.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
  have hc : ContinuousAt (fun y : Z => (y,(0 : V))) x :=
    continuousAt_id.prodMk continuousAt_const
  apply hc.congr
  filter_upwards with y
  exact Prod.ext rfl (map_zero (A.coordChange (A.indexAt y) i y)).symm

abbrev poleSpace : TopCat.{0} :=
  TopCat.of {p : A.TotalSpace × ℝ // (p.1.2 : V) ≠ 0 ∨ p.2 ≠ 0}

def poleMap (t : ℝ) (ht : t ≠ 0) : TopCat.of Z ⟶ poleSpace A :=
  TopCat.ofHom ⟨fun x => ⟨(coreZero A x,t),Or.inr ht⟩,
    ((coreZero_continuous A).prodMk continuous_const).subtype_mk _⟩

def poleProjection : poleSpace A ⟶ TopCat.of Z :=
  TopCat.ofHom ⟨fun p => p.val.1.1,A.continuous_proj.comp (continuous_fst.comp continuous_subtypeVal)⟩

def poleDifference : TotalDual (poleSpace A) →ₗ[ℚ] TotalDual (TopCat.of Z) :=
  pullDual (poleMap A 1 one_ne_zero) - pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero))

theorem pole_pull (t : ℝ) (ht : t ≠ 0) (a : TotalDual (TopCat.of Z)) :
    pullDual (poleMap A t ht) (pullDual (poleProjection A) a) = a := by
  rw [← pullDual_comp,show poleMap A t ht ≫ poleProjection A = 𝟙 (TopCat.of Z) from rfl,
    pullDual_id]

theorem poleDifference_base (a : TotalDual (TopCat.of Z)) :
    poleDifference A (pullDual (poleProjection A) a) = 0 := by
  rw [poleDifference,LinearMap.sub_apply,pole_pull,pole_pull,sub_self]

def reduceSouth : Module.End ℚ (TotalDual (poleSpace A)) :=
  LinearMap.id - (pullDual (poleProjection A)).comp
    (pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)))

theorem reduceSouth_spec (c : TotalDual (poleSpace A)) :
    pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) (reduceSouth A c) = 0 ∧
    pullDual (poleMap A 1 one_ne_zero) (reduceSouth A c) = poleDifference A c := by
  rw [reduceSouth,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    map_sub,map_sub,pole_pull,pole_pull,sub_self]
  exact ⟨rfl,rfl⟩

end KingWalterExperiment
