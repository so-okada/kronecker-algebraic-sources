import KingWalterMixedComplement

/-! The split maps are continuous on total spaces. The image and kernel
summands together recover the trivial bundle by a homeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace KingWalterExperiment
open scoped Topology

variable {X V ι : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ X V ι) {n : ℕ} (c : Fin n → ι) (f : Fin n → C(X,ℝ))

def totalInto (u : A.TotalSpace) : Fin n → V :=
  coreInto A c f (A.indexAt u.1) u.1 u.2

def totalBack (p : X × (Fin n → V)) : A.TotalSpace :=
  ⟨p.1, coreBack A c f (A.indexAt p.1) p.1 p.2⟩

variable (hf : coreCover A c f)

include hf in
theorem totalInto_continuous : Continuous (totalInto A c f) := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := A.indexAt p.1
  have hp : p ∈ (A.localTriv i).source :=
    (A.mem_localTriv_source i p).mpr (A.mem_baseSet_at p.1)
  have hn := (A.localTriv i).open_source.mem_nhds hp
  have hv := ((A.localTriv i).continuousOn.continuousAt hn).snd
  have hc : ContinuousAt (fun u : A.TotalSpace =>
      coreInto A c f i u.1 ((A.localTriv i) u).2) p := by
    rw [continuousAt_pi]
    intro j
    exact weighted_change_continuousAt A (f j) i (c j)
      (fun u : A.TotalSpace => u.1) (fun u => ((A.localTriv i) u).2)
      p A.continuous_proj.continuousAt hv
      (fun h => ⟨A.mem_baseSet_at p.1,hf.1 j h⟩)
  apply hc.congr
  filter_upwards [hn] with u hu
  exact coreInto_change A c f hf (A.indexAt u.1) i u.1 (A.mem_baseSet_at u.1)
    ((A.mem_localTriv_source i u).mp hu) u.2

include hf in
theorem totalBack_continuous : Continuous (totalBack A c f) := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := A.indexAt p.1
  have hi : p.1 ∈ A.baseSet i := A.mem_baseSet_at p.1
  have hn : ∀ᶠ q in 𝓝 p, q.1 ∈ A.baseSet i :=
    continuousAt_fst.preimage_mem_nhds ((A.isOpen_baseSet i).mem_nhds hi)
  have ht : totalBack A c f ⁻¹' (A.localTriv i).source ∈ 𝓝 p := by
    filter_upwards [hn] with q hq
    exact (A.mem_localTriv_source i _).mpr hq
  apply ((A.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
  have hc : ContinuousAt (fun q : X × (Fin n → V) => (q.1,coreBack A c f i q.1 q.2)) p :=
    continuousAt_fst.prodMk (coreBack_continuousAt A c f hf i p hi)
  apply hc.congr
  filter_upwards [hn] with q hq
  exact Prod.ext rfl (coreBack_change A c f hf (A.indexAt q.1) i q.1
    (A.mem_baseSet_at q.1) hq q.2).symm

include hf in
theorem totalBack_into (u : A.TotalSpace) :
    totalBack A c f (u.1,totalInto A c f u) = u := by
  rcases u with ⟨x,v⟩
  exact congrArg (fun z : V => (⟨x,z⟩ : A.TotalSpace))
    (coreBack_into A c f hf _ x (A.mem_baseSet_at x) v)

abbrev coreSum := {p : A.TotalSpace × (Fin n → V) // coreProjection A c f p.1.1 p.2 = 0}

def coreDecompose (p : X × (Fin n → V)) : coreSum A c f :=
  ⟨(totalBack A c f p, p.2 - coreProjection A c f p.1 p.2), by
    change coreProjection A c f p.1 (p.2 - coreProjection A c f p.1 p.2) = 0
    rw [map_sub, coreProjection_idempotent A c f hf, sub_self]⟩

def coreAssemble (p : coreSum A c f) : X × (Fin n → V) :=
  (p.val.1.1,totalInto A c f p.val.1 + p.val.2)

include hf in
theorem coreDecompose_assemble (p : coreSum A c f) :
    coreDecompose A c f hf (coreAssemble A c f p) = p := by
  rcases p with ⟨⟨⟨x,v⟩,w⟩,hw⟩
  change V at v
  let j := coreInto A c f (A.indexAt x) x
  let r := coreBack A c f (A.indexAt x) x
  have h (a : V) : r (j a) = a := coreBack_into A c f hf _ x (A.mem_baseSet_at x) a
  have hz : j (r w) = 0 := hw
  have he : r w = 0 := (h _).symm.trans ((congrArg r hz).trans (map_zero r))
  have hr : r (j v + w) = v := by rw [map_add,h,he,add_zero]
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z : V => (⟨x,z⟩ : A.TotalSpace)) hr
  · change j v + w - j (r (j v + w)) = w
    rw [hr,add_comm (j v) w,add_sub_cancel_right]

def coreStabilization : (X × (Fin n → V)) ≃ₜ coreSum A c f where
  toFun := coreDecompose A c f hf
  invFun := coreAssemble A c f
  left_inv p := by
    refine Prod.ext rfl ?_
    change coreProjection A c f p.1 p.2 + (p.2 - coreProjection A c f p.1 p.2) = p.2
    rw [add_comm,sub_add_cancel]
  right_inv := coreDecompose_assemble A c f hf
  continuous_toFun := ((totalBack_continuous A c f hf).prodMk
    (continuous_snd.sub (coreProjection_continuous A c f hf))).subtype_mk _
  continuous_invFun := by
    have hp : Continuous fun p : coreSum A c f => p.val.1 := continuous_subtypeVal.fst
    exact (A.continuous_proj.comp hp).prodMk
      (((totalInto_continuous A c f hf).comp hp).add continuous_subtypeVal.snd)

end KingWalterExperiment
