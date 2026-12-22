import KroneckerBLMMRTowerIncidence
import KroneckerBLMMRTowerBijective

/-!
# Closedness of the orbit relation for partial flags

Scale each isomorphism to norm one. In the other direction central
stability makes every unit intertwiner invertible, and an invertible
map carrying a step into itself carries that step onto itself.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BLMMRPrimitive.Flags.Tower

variable {m : ℕ} {R : Finset Label}

private theorem gauge_ne (hr : R.Nonempty) (g : Gauge R) :
    (fun t => LinearMap.toContinuousLinearMap (g t).toLinearMap) ≠ (0 : EndPair R) := by
  intro he
  obtain ⟨i,hi⟩ := hr
  let p : ↥(part i.1 R) := ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  let v : Fibre R i.1 := fun _ => 1
  have hz : g i.1 v = 0 := congrArg (fun F : EndPair R => F i.1 v) he
  have hv : v = 0 := (g i.1).injective (hz.trans (map_zero (g i.1)).symm)
  exact one_ne_zero (congrFun hv p)

theorem related_iff_incidence (hr : R.Nonempty) (K : Cut) (A B : Rep m R) :
    Related K A B ↔ ∃ f : UnitPair R, ((A,B),f) ∈ incidence m R K := by
  constructor
  · rintro ⟨g,hg,hi⟩
    let G : EndPair R := fun t => LinearMap.toContinuousLinearMap (g t).toLinearMap
    let a := (‖G‖ : ℂ)⁻¹
    have hu : a • G ∈ Metric.sphere (0 : EndPair R) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (gauge_ne hr g)
    refine ⟨⟨a • G,hu⟩, ?_, ?_⟩
    · intro t k hk x hx
      exact (stepSpace R t k).smul_mem a ((hg t k hk x).mpr hx)
    · intro j x
      change a • g false (arrowMap A.val j x) = arrowMap B.val j (a • g true x)
      rw [map_smul, hi j x]
  · rintro ⟨f,hf,hi⟩
    let L : ∀ t, Fibre R t →ₗ[ℂ] Fibre R t := fun t => (f.val t).toLinearMap
    have hn : ¬ ∀ t, L t = 0 := by
      intro he
      have hz : f.val = 0 := by
        funext t
        apply ContinuousLinearMap.ext
        intro x
        exact LinearMap.congr_fun (he t) x
      have hu : ‖f.val‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using f.property
      rw [hz, norm_zero] at hu
      exact zero_ne_one hu
    have hb := central_bijective A B L hn hi
    let g : Gauge R := fun t => LinearEquiv.ofBijective (L t) (hb t)
    refine ⟨g, ?_, hi⟩
    intro t k hk x
    exact reflects_step (g t) k (hf t k hk) x

theorem related_closed (hr : R.Nonempty) (K : Cut) :
    IsClosed {p : Rep m R × Rep m R | Related K p.1 p.2} := by
  let : ProperSpace (EndPair R) := FiniteDimensional.proper ℂ (EndPair R)
  let : CompactSpace (UnitPair R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EndPair R) 1)
  have he : {p : Rep m R × Rep m R | Related K p.1 p.2} = Prod.fst '' incidence m R K := by
    ext p
    rw [Set.mem_ofPred_eq, related_iff_incidence hr]
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨(p,f),hf,rfl⟩
    · rintro ⟨⟨q,f⟩,hf,rfl⟩
      exact ⟨f,hf⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace (incidence m R K) (incidence_closed m R K)

end BLMMRPrimitive.Flags.Tower
end
