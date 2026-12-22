import KingWalterRecoverCoordinates

/-! Represent the pullback of a bundle from the extended base by a continuous
projection. Both directions use the topology of the original total space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable {X Z V H ι κ : Type} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup H] [NormedSpace ℂ H]

def projectionFamily (R : Z → H →ₗ[ℂ] H) : Prop :=
  (Continuous fun p : Z × H => R p.1 p.2) ∧ ∀ z v, R z (R z v) = R z v

def realizesCore (q : X → Z) (A : VectorBundleCore ℂ X V ι) (R : Z → H →ₗ[ℂ] H)
    (j : X → V →ₗ[ℂ] H) (r : X → H →ₗ[ℂ] V) : Prop :=
  projectionFamily R ∧ Continuous (embedTotal A j) ∧ Continuous (recoverTotal A r) ∧
    (∀ x v, r x (j x v) = v) ∧ (∀ x w, j x (r x w) = R (q x) w)

/-- The ambient projector splits through one model vector space at every
point of the extended base, including outside the image of the classifier. -/
def uniformImage (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : Z → H →ₗ[ℂ] H) : Prop :=
  ∀ z, ∃ a : V →ₗ[ℂ] H, ∃ b : H →ₗ[ℂ] V, (∀ v, b (a v) = v) ∧ ∀ w, a (b w) = P z w

theorem projected_core [FiniteDimensional ℂ V] [CompactSpace Z] [T2Space Z]
    (q : X → Z) (hq : Continuous q) (A : VectorBundleCore ℂ X V ι)
    (B : VectorBundleCore ℂ Z V κ) (hb : hasFiberComparison q A B) :
    ∃ n : ℕ, ∃ R : Z → (Fin n → V) →ₗ[ℂ] (Fin n → V),
      ∃ j : X → V →ₗ[ℂ] (Fin n → V), ∃ r : X → (Fin n → V) →ₗ[ℂ] V,
        realizesCore q A R j r ∧ uniformImage V R := by
  obtain ⟨L,hL,ht⟩ := hb
  obtain ⟨n,c,f,hf⟩ := coreCover_exists B
  let R := coreProjection B c f
  let F (x : X) : V →ₗ[ℂ] V := L x
  have hF (x : X) : Function.Bijective (F x) := hL x
  let e := fun x => LinearEquiv.ofBijective (F x) (hF x)
  let j := fun x => (coreInto B c f (B.indexAt (q x)) (q x)).comp (e x).toLinearMap
  let r := fun x => (e x).symm.toLinearMap.comp (coreBack B c f (B.indexAt (q x)) (q x))
  have hj : Continuous (embedTotal A j) := (totalInto_continuous B c f hf).comp ht
  have h₁ (x : X) (v : V) : r x (j x v) = v := by
    change (e x).symm (coreBack B c f (B.indexAt (q x)) (q x)
      (coreInto B c f (B.indexAt (q x)) (q x) (e x v))) = v
    rw [coreBack_into B c f hf _ _ (B.mem_baseSet_at _),LinearEquiv.symm_apply_apply]
  have h₂ (x : X) (w : Fin n → V) : j x (r x w) = R (q x) w := by
    change coreInto B c f (B.indexAt (q x)) (q x) (e x ((e x).symm
      (coreBack B c f (B.indexAt (q x)) (q x) w))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hp : Continuous fun p : X × (Fin n → V) => j p.1 (r p.1 p.2) := by
    simp only [h₂]
    exact (coreProjection_continuous B c f hf).comp ((hq.comp continuous_fst).prodMk continuous_snd)
  refine ⟨n,R,j,r,⟨⟨coreProjection_continuous B c f hf,coreProjection_idempotent B c f hf⟩,
    hj,recoverTotal_continuous A j r hj h₁ hp,h₁,h₂⟩,?_⟩
  intro z
  exact ⟨coreInto B c f (B.indexAt z) z,coreBack B c f (B.indexAt z) z,
    coreBack_into B c f hf _ z (B.mem_baseSet_at z),fun _ => rfl⟩

end KingWalterExperiment
