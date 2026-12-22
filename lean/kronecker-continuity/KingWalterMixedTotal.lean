import KingWalterMixedComparison

/-! A continuous map of total spaces over the first-factor classifier,
linear and bijective on every fiber. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum
open scoped Topology Matrix
variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

variable {α : D.V → ℤ} (hα : degree D α = 1) {n : ℕ}
  (c : Fin n → Y) (f : Fin n → C(Y,ℝ)) (hf : SupportsFrames D hz P c f)


def chosenPivots (x : Y × Y) : vertexPivots D n :=
  Classical.choose (familyChart_cover actualGeometry (vertexMap D hz P hα c f hf x.1))

theorem chosenPivots_mem (x : Y × Y) :
    x ∈ refined D hz P hα c f hf x (chosenPivots D hz P hα c f hf x) :=
  ⟨⟨(sectionDomain_spec D hz P x.1).2.1,Classical.choose_spec
    (familyChart_cover actualGeometry (vertexMap D hz P hα c f hf x.1))⟩,
    (sectionDomain_spec D hz P x.2).2.1⟩

variable {ι : Type} [Fintype ι] (s t : ι → D.V)

def mixedFiberMap (x : Y × Y) :
    (homBundle D s t hz P hα).Fiber x →ₗ[ℂ]
      (mixedBundle D hz P hα n s t).Fiber (extendFirst D hz P hα c f hf x) :=
  (compareBlocks D hz P hα c f hf s t x (chosenPivots D hz P hα c f hf x)
    ⟨x,chosenPivots_mem D hz P hα c f hf x⟩).toLinearMap

theorem mixedFiberMap_bijective (x : Y × Y) :
    Function.Bijective (mixedFiberMap D hz P hα c f hf s t x) :=
  compareBlocks_bijective D hz P hα c f hf s t x (chosenPivots D hz P hα c f hf x)
    ⟨x,chosenPivots_mem D hz P hα c f hf x⟩

def mixedTotalMap : (homBundle D s t hz P hα).TotalSpace →
    (mixedBundle D hz P hα n s t).TotalSpace :=
  fun u => ⟨extendFirst D hz P hα c f hf u.1,mixedFiberMap D hz P hα c f hf s t u.1 u.2⟩

theorem mixedTotalMap_chart (i : Y × Y) (I : vertexPivots D n)
    (u : (homBundle D s t hz P hα).TotalSpace) (h : u.1 ∈ refined D hz P hα c f hf i I) :
    (mixedBundle D hz P hα n s t).localTriv (I,i.2) (mixedTotalMap D hz P hα c f hf s t u) =
      (extendFirst D hz P hα c f hf u.1, compareBlocks D hz P hα c f hf s t i I ⟨u.1,h⟩
        (((homBundle D s t hz P hα).localTriv i) u).2) := by
  apply Prod.ext
  · rfl
  · exact compareBlocks_transition D hz P hα c f hf s t u.1 i
      (chosenPivots D hz P hα c f hf u.1) I u.1 (chosenPivots_mem D hz P hα c f hf u.1) h u.2

theorem mixedTotalMap_continuous : Continuous (mixedTotalMap D hz P hα c f hf s t) := by
  let S := homBundle D s t hz P hα
  let T := mixedBundle D hz P hα n s t
  let F := mixedTotalMap D hz P hα c f hf s t
  let W (i : Y × Y) (I : vertexPivots D n) : Set S.TotalSpace :=
    {u | u.1 ∈ refined D hz P hα c f hf i I}
  have hopen (i : Y × Y) (I : vertexPivots D n) : IsOpen (W i I) :=
    (refined_open D hz P hα c f hf i I).preimage S.continuous_proj
  have h (i : Y × Y) (I : vertexPivots D n) :
      ContinuousOn (T.localTriv (I,i.2) ∘ F) (W i I) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let p : W i I → refined D hz P hα c f hf i I := fun u => ⟨u.val.1,u.property⟩
    have hc : Continuous (fun u : W i I => u.val.1) := S.continuous_proj.comp continuous_subtypeVal
    have hp : Continuous p := hc.subtype_mk _
    have hm := (compareBlocks_continuous D hz P hα c f hf s t i I).comp hp
    have hs : W i I ⊆ (S.localTriv i).source :=
      fun u hu => (S.mem_localTriv_source i u).mpr
        (refined_domains D hz P hα c f hf i I u.1 hu).1
    have ht := continuousOn_iff_continuous_domRestrict.mp ((S.localTriv i).continuousOn.mono hs)
    exact (((extendFirst_continuous D hz P hα c f hf).comp hc).prodMk
      (hm.clm_apply ht.snd)).congr fun u =>
        (mixedTotalMap_chart D hz P hα c f hf s t i I u.val u.property).symm
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨I,hI⟩ := refined_cover D hz P hα c f hf u.1
  have hw : W u.1 I ∈ 𝓝 u := (hopen u.1 I).mem_nhds hI
  have ht : F ⁻¹' (T.localTriv (I,u.1.2)).source ∈ 𝓝 u :=
    Filter.mem_of_superset hw fun v hv =>
      (T.mem_localTriv_source (I,u.1.2) (F v)).mpr
        (refined_domains D hz P hα c f hf u.1 I v.1 hv).2
  apply ((T.localTriv (I,u.1.2)).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
  exact (h u.1 I).continuousAt hw

end KingWalterExperiment
