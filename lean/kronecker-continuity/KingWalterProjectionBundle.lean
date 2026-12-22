import KingWalterFixedAtlas
import KingWalterMovingColumn

/-! Package the image of an idempotent of constant rank as a complex
vector bundle core. Retain continuous comparison maps on total spaces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace KingWalterExperiment
open scoped Topology

variable {Z H E : Type} [TopologicalSpace Z] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Z → H →ₗ[ℂ] H)

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ E]
  {U : Z → Set Z} {j : Z → Z → E →ₗ[ℂ] H} {r : Z → Z → H →ₗ[ℂ] E}
  (h : frameCover P U j r)

def projectionCore : VectorBundleCore ℂ Z E Z where
  baseSet := U
  isOpen_baseSet i := (h i).1
  indexAt := id
  mem_baseSet_at x := (h x).2.1
  coordChange i k x := ((r k x).comp (j i x)).toContinuousLinearMap
  coordChange_self i x hx := ((h i).2.2.2 x hx).1
  continuousOn_coordChange := frameCover_continuous P h
  coordChange_comp i k m x hx v := by
    change r m x (j k x (r k x (j i x v))) = r m x (j i x v)
    rw [frameCover_transition P h i k x hx.1.1 hx.1.2]

theorem projectionCore_embed :
    Continuous (embedTotal (projectionCore P h) (fun x => j x x)) := by
  let A := projectionCore P h
  rw [continuous_iff_continuousAt]
  intro p
  let i := p.1
  have hp : p ∈ (A.localTriv i).source := (A.mem_localTriv_source i p).mpr (h i).2.1
  have hn := (A.localTriv i).open_source.mem_nhds hp
  apply ContinuousOn.continuousAt _ hn
  rw [continuousOn_iff_continuous_domRestrict]
  let D := (A.localTriv i).source
  let x : D → U i := fun u => ⟨u.val.1,(A.mem_localTriv_source i _).mp u.property⟩
  have hx : Continuous x := (A.continuous_proj.comp continuous_subtypeVal).subtype_mk _
  have hv := (continuousOn_iff_continuous_domRestrict.mp (A.localTriv i).continuousOn).snd
  have hj (v : E) : Continuous (fun y : U i => j i y.val v) :=
    continuousOn_iff_continuous_domRestrict.mp ((h i).2.2.1 v)
  have hc := (joint_linear_continuity (fun y : U i => j i y.val) hj).comp (hx.prodMk hv)
  apply hc.congr
  intro u
  exact frameCover_transition P h u.val.1 i u.val.1 (h u.val.1).2.1
    (x u).property u.val.2

theorem projection_bundle (hp : projectionFamily P)
    (hf : ∀ z, ∃ a : E →ₗ[ℂ] H, fixedFrame (P z) a) :
    ∃ A : VectorBundleCore ℂ Z E Z, ∃ J : Z → E →ₗ[ℂ] H, ∃ K : Z → H →ₗ[ℂ] E,
      realizesCore id A P J K := by
  obtain ⟨O,a,b,hc⟩ := frameCover_exists P hp hf
  let A := projectionCore P hc
  let J := fun z => a z z
  let K := fun z => b z z
  have hj : Continuous (embedTotal A J) := projectionCore_embed P hc
  have hl (z v) : K z (J z v) = v := ((hc z).2.2.2 z (hc z).2.1).1 v
  have hr (z w) : J z (K z w) = P z w := ((hc z).2.2.2 z (hc z).2.1).2 w
  have he : Continuous fun p : Z × H => J p.1 (K p.1 p.2) := by
    simp only [hr]
    exact hp.1
  exact ⟨A,J,K,hp,hj,recoverTotal_continuous A J K hj hl he,hl,hr⟩

end KingWalterExperiment
