import KingWalterPoleEqual

/-! Gluing an existing fiber class to one additional chart
by the dual Mayer–Vietoris sequence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

theorem poleOver_open {U : Set Z} (h : IsOpen U) : IsOpen (poleOver A U) :=
  h.preimage (poleProjection A).hom.continuous

theorem extendsFiber_union [FiniteDimensional ℂ V]
    (U W : Set Z) (hu : IsOpen U) (hw : IsOpen W) (i : ι) (hi : W ⊆ A.baseSet i)
    {n : ℕ} (hn : 0 < n) (hd : fiberDetection (suspendedFiber V) n)
    {μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n)}
    (he : extendsFiber A U μ) : extendsFiber A (U ∪ W) μ := by
  obtain ⟨a,ha,hs⟩ := normalize_fiber A U hn he
  obtain ⟨b,hb,ht⟩ := normalize_fiber A W hn (extendsFiber_chart A W i hi μ)
  let X := TopCat.of (poleOver A (U ∪ W))
  let L : Set X := Subtype.val ⁻¹' poleOver A U
  let R : Set X := Subtype.val ⁻¹' poleOver A W
  have hl : IsOpen L := (poleOver_open A hu).preimage continuous_subtypeVal
  have hr : IsOpen R := (poleOver_open A hw).preimage continuous_subtypeVal
  have hc (p : X) : p ∈ L ∨ p ∈ R := p.property
  let f : TopCat.of L ⟶ TopCat.of (poleOver A U) :=
    TopCat.ofHom ⟨fun p => ⟨p.val.val,p.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let g : TopCat.of R ⟶ TopCat.of (poleOver A W) :=
    TopCat.ofHom ⟨fun p => ⟨p.val.val,p.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let j : TopCat.of (L ∩ R : Set X) ⟶ TopCat.of (poleOver A (U ∩ W)) :=
    TopCat.ofHom ⟨fun p => ⟨p.val.val,p.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  have h₁ : U ∩ W ⊆ U := Set.inter_subset_left
  have h₂ : U ∩ W ⊆ W := Set.inter_subset_right
  have u := shrink_values A h₁ ha hs
  have w := shrink_values A h₂ hb ht
  have hagree := pole_chart_unique A (U ∩ W) i (h₂.trans hi) hd u.1 u.2 w.1 w.2
  let d := a.comp (inducedQ f n)
  let e := b.comp (inducedQ g n)
  have hde (z) : d (inducedQ (overlapLeft X L R) n z) = e (inducedQ (overlapRight X L R) n z) := by
    have h := DFunLike.congr_fun hagree (inducedQ j n z)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,inducedQ_comp,inducedQ_comp] at h
    unfold d e
    rw [LinearMap.comp_apply,LinearMap.comp_apply,inducedQ_comp,inducedQ_comp]
    exact h
  obtain ⟨c,cl,cr⟩ := glue_degree X L R hl hr hc n d e hde
  refine ⟨c,?_⟩
  intro x z
  rcases x.property with hx | hx
  · let k : TopCat.of (suspendedFiber V) ⟶ TopCat.of L :=
      TopCat.ofHom ⟨fun p => ⟨poleAtOver A (U ∪ W) x p,hx⟩,
        (poleAtOver A (U ∪ W) x).hom.continuous.subtype_mk _⟩
    have h := cl (inducedQ k n z)
    unfold d at h
    rw [LinearMap.comp_apply,inducedQ_comp,inducedQ_comp] at h
    exact h.trans (ha ⟨x.val,hx⟩ z)
  · let k : TopCat.of (suspendedFiber V) ⟶ TopCat.of R :=
      TopCat.ofHom ⟨fun p => ⟨poleAtOver A (U ∪ W) x p,hx⟩,
        (poleAtOver A (U ∪ W) x).hom.continuous.subtype_mk _⟩
    have h := cr (inducedQ k n z)
    unfold e at h
    rw [LinearMap.comp_apply,inducedQ_comp,inducedQ_comp] at h
    exact h.trans (hb ⟨x.val,hx⟩ z)

end KingWalterExperiment
