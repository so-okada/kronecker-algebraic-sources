import KingWalterFixedFrames

/-! Local coordinates for a family of idempotents of fixed rank. Extend
frame maps arbitrarily outside each domain and prove compatibility and
continuity of the transitions on the actual intersections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable {Z H E : Type} [TopologicalSpace Z] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Z → H →ₗ[ℂ] H)

theorem fixed_frame_neighborhood [FiniteDimensional ℂ H] (hp : projectionFamily P)
    (a : Z) (L : E →ₗ[ℂ] H) (hL : fixedFrame (P a) L) :
    ∃ U : Set Z, IsOpen U ∧ a ∈ U ∧ ∃ j : Z → E →ₗ[ℂ] H,
      (∀ v, ContinuousOn (fun x => j x v) U) ∧ ∀ x ∈ U, fixedFrame (P x) (j x) := by
  classical
  obtain ⟨U,ho,ha,J,K,hj,_,hl,hr,h₁,h₂⟩ := kernel_frames P hp.1 hp.2 a
  let j := fun x => if h : x ∈ U then (J ⟨x,h⟩).toLinearMap.comp L else 0
  have he (x : Z) (hx : x ∈ U) : j x = (J ⟨x,hx⟩).toLinearMap.comp L :=
    dite_eq_left hx
  refine ⟨U,ho,ha,j,?_,?_⟩
  · intro v
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hj.clm_apply (continuous_const (y := L v))).congr
    intro u
    exact DFunLike.congr_fun (he u.val u.property).symm v
  · intro x hx
    let u : U := ⟨x,hx⟩
    rw [he x hx]
    have hinj : Function.Injective (J u) :=
      Function.LeftInverse.injective (show Function.LeftInverse (K u) (J u) from hl u)
    refine ⟨hinj.comp hL.1,?_⟩
    intro w
    constructor
    · intro hw
      have hh : P a (K u w) = K u w := (h₂ u w).trans (congrArg (K u) hw)
      obtain ⟨v,hv⟩ := (hL.2 _).mp hh
      exact ⟨v,(congrArg (J u) hv).trans (hr u w)⟩
    · rintro ⟨v,rfl⟩
      exact (h₁ u (L v)).trans (congrArg (J u) ((hL.2 _).mpr ⟨v,rfl⟩))

def frameCover (U : Z → Set Z) (j : Z → Z → E →ₗ[ℂ] H) (r : Z → Z → H →ₗ[ℂ] E) : Prop :=
  ∀ i, IsOpen (U i) ∧ i ∈ U i ∧ (∀ v, ContinuousOn (fun x => j i x v) (U i)) ∧
    ∀ x ∈ U i, (∀ v, r i x (j i x v) = v) ∧ ∀ w, j i x (r i x w) = P x w

theorem frameCover_exists [FiniteDimensional ℂ H] (hp : projectionFamily P)
    (h : ∀ x, ∃ L : E →ₗ[ℂ] H, fixedFrame (P x) L) :
    ∃ U : Z → Set Z, ∃ j : Z → Z → E →ₗ[ℂ] H, ∃ r : Z → Z → H →ₗ[ℂ] E, frameCover P U j r := by
  choose L hL using h
  choose U ho ha j hc hj using fun i => fixed_frame_neighborhood P hp i (L i) (hL i)
  choose b hb using fun i x => linear_splitting (j i x)
  let r := fun i x => (b i x).comp (P x)
  refine ⟨U,j,r,fun i => ⟨ho i,ha i,hc i,?_⟩⟩
  intro x hx
  have hf := hj i x hx
  constructor
  · intro v
    change b i x (P x (j i x v)) = v
    rw [(hf.2 _).mpr ⟨v,rfl⟩]
    exact hf.1 (hb i x v)
  · intro w
    change j i x (b i x (P x w)) = P x w
    obtain ⟨v,hv⟩ := (hf.2 (P x w)).mp (hp.2 x w)
    rw [← hv,hb]

variable {U : Z → Set Z} {j : Z → Z → E →ₗ[ℂ] H} {r : Z → Z → H →ₗ[ℂ] E}
  (h : frameCover P U j r)

include h in
theorem frameCover_transition (i k : Z) (x : Z) (hi : x ∈ U i) (hk : x ∈ U k) (v : E) :
    j k x (r k x (j i x v)) = j i x v := by
  obtain ⟨hl,hr⟩ := (h i).2.2.2 x hi
  rw [((h k).2.2.2 x hk).2,← hr (j i x v),hl]

include h in
theorem frameCover_continuous [FiniteDimensional ℂ E] [FiniteDimensional ℂ H] (i k : Z) :
    ContinuousOn (fun x => ((r k x).comp (j i x)).toContinuousLinearMap) (U i ∩ U k) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
  intro v
  let D := U i ∩ U k
  let J := fun x : D => j k x.val
  let K := fun x : D => r k x.val
  have hJ (w) : Continuous fun x => J x w :=
    ((h k).2.2.1 w).comp_continuous continuous_subtypeVal (fun x => x.property.2)
  have hK (x : D) (w : E) : K x (J x w) = w := ((h k).2.2.2 _ x.property.2).1 w
  let w := fun x : D => K x (j i x.val v)
  have hw : Continuous (fun x => J x (w x)) := by
    have hc : Continuous fun x : D => j i x.val v :=
      ((h i).2.2.1 v).comp_continuous continuous_subtypeVal (fun x => x.property.1)
    exact hc.congr fun x => (frameCover_transition P h i k x.val x.property.1 x.property.2 v).symm
  exact continuous_recover J K hJ (fun x => (K x).continuous_of_finiteDimensional) hK w hw

end KingWalterExperiment
