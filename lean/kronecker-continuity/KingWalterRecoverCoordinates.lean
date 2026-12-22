import KingWalterKernelFrames

/-! Recover a continuous family of vectors from their images under injective
linear maps. No continuity assumption is needed on the given left inverses. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable {X V H : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem continuous_recover [FiniteDimensional ℂ V]
    (J : X → V →ₗ[ℂ] H) (K : X → H →ₗ[ℂ] V)
    (hJ : ∀ v, Continuous fun x => J x v)
    (hK : ∀ x, Continuous (K x)) (hk : ∀ x v, K x (J x v) = v)
    (w : X → V) (hw : Continuous fun x => J x (w x)) :
    Continuous w := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  rw [continuous_iff_continuousAt]
  intro a
  let M := fun x => ((K a).comp (J x)).toContinuousLinearMap
  have hm : Continuous M := by
    rw [continuous_clm_apply]
    exact fun v => (hK a).comp (hJ v)
  have ha : M a = 1 := ContinuousLinearMap.ext (hk a)
  have hu : IsUnit (M a) := by rw [ha]; exact isUnit_one
  have hi : ContinuousAt Ring.inverse (M a) := by
    obtain ⟨u,he⟩ := hu
    rw [← he]
    exact NormedRing.inverse_continuousAt u
  have hc : ContinuousAt (fun x => Ring.inverse (M x) (K a (J x (w x)))) a :=
    (hi.comp hm.continuousAt).clm_apply ((hK a).comp hw).continuousAt
  apply hc.congr
  filter_upwards [(Units.isOpen.preimage hm).mem_nhds hu] with x hx
  have h : Ring.inverse (M x) * M x = 1 := by
    obtain ⟨u,he⟩ := (show IsUnit (M x) from hx)
    rw [← he,Ring.inverse_unit]
    exact u.inv_val
  exact congrArg (fun L : V →L[ℂ] V => L (w x)) h

variable {ι : Type} (A : VectorBundleCore ℂ X V ι)

def embedTotal (j : X → V →ₗ[ℂ] H) (p : A.TotalSpace) : H := j p.1 p.2

def recoverTotal (r : X → H →ₗ[ℂ] V) (p : X × H) : A.TotalSpace := ⟨p.1, r p.1 p.2⟩

theorem recoverTotal_continuous [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (j : X → V →ₗ[ℂ] H) (r : X → H →ₗ[ℂ] V)
    (hj : Continuous (embedTotal A j)) (hr : ∀ x v, r x (j x v) = v)
    (hp : Continuous fun p : X × H => j p.1 (r p.1 p.2)) :
    Continuous (recoverTotal A r) := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := A.indexAt p.1
  let U := {q : X × H | q.1 ∈ A.baseSet i}
  have hn : U ∈ 𝓝 p :=
    ((A.isOpen_baseSet i).preimage continuous_fst).mem_nhds (A.mem_baseSet_at p.1)
  have ht : recoverTotal A r ⁻¹' (A.localTriv i).source ∈ 𝓝 p := hn
  apply ((A.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
  apply ContinuousOn.continuousAt _ hn
  rw [continuousOn_iff_continuous_domRestrict]
  let x := fun u : U => u.val.1
  let J := fun u : U => (j (x u)).comp (A.coordChange i (A.indexAt (x u)) (x u)).toLinearMap
  let K := fun u : U => (A.coordChange (A.indexAt (x u)) i (x u)).toLinearMap.comp (r (x u))
  have hx : Continuous x := continuous_subtypeVal.fst
  have hJ (v : V) : Continuous (fun u => J u v) := by
    let g := fun u : U => (x u,v)
    have hg : Continuous g := hx.prodMk continuous_const
    have hm : ∀ u, g u ∈ (A.localTriv i).target :=
      fun u => (A.mem_localTriv_target i _).mpr u.property
    exact hj.comp ((A.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
      hg hm)
  have hk (u : U) (v : V) : K u (J u v) = v := by
    have hu : x u ∈ A.baseSet i := u.property
    change A.coordChange (A.indexAt (x u)) i (x u)
      (r (x u) (j (x u) (A.coordChange i (A.indexAt (x u)) (x u) v))) = v
    rw [hr,A.coordChange_comp _ _ _ _ ⟨⟨hu,A.mem_baseSet_at _⟩,hu⟩,A.coordChange_self _ _ hu]
  let w := fun u : U => K u u.val.2
  have hw : Continuous fun u => J u (w u) := by
    have he : Continuous (fun u : U => j (x u) (r (x u) u.val.2)) :=
      hp.comp continuous_subtypeVal
    apply he.congr
    intro u
    have hu : x u ∈ A.baseSet i := u.property
    change j (x u) (r (x u) u.val.2) =
      j (x u) (A.coordChange i (A.indexAt (x u)) (x u)
        (A.coordChange (A.indexAt (x u)) i (x u) (r (x u) u.val.2)))
    rw [A.coordChange_comp _ _ _ _ ⟨⟨A.mem_baseSet_at _,hu⟩,A.mem_baseSet_at _⟩,
      A.coordChange_self _ _ (A.mem_baseSet_at _)]
  exact hx.prodMk (continuous_recover J K hJ (fun u => (K u).continuous_of_finiteDimensional)
    hk w hw)

end KingWalterExperiment
