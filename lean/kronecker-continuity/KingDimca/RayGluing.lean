import RayAssembly

/-!
# Gluing along rays

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

theorem compact_projection_closed {K X : Type} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] : IsClosedMap (Prod.snd : K × X → X) := by
  intro S hs
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have sub : (univ : Set K) ×ˢ ({x} : Set X) ⊆ Sᶜ := by
    intro z hz h
    exact hx ⟨z, h, hz.2⟩
  obtain ⟨U, V, _, hv, hu, hV, h⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hs.isOpen_compl sub
  refine ⟨V, ?_, hv, hV (mem_singleton _)⟩
  rintro _ hy ⟨z, hz, rfl⟩
  exact h (show z ∈ U ×ˢ V from ⟨hu (mem_univ _), hy⟩) hz

#print axioms KingDimcaExperiment.compact_projection_closed

/-- For a height-preserving parametrization with compact reference fiber,
continuity of the forward map already implies continuity of the inverse. -/
theorem compact_parameter_inverse {K X T : Type} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace T]
    (e : K × T ≃ X) (h : C(X, T)) (he : ∀ p, h (e p) = p.2)
    (ce : Continuous e) : Continuous e.symm := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  let p := fun z : K × X => (z.1, h z.2)
  have cp : Continuous p := continuous_fst.prodMk (h.continuous.comp continuous_snd)
  have eq : e.symm ⁻¹' S = Prod.snd '' (p ⁻¹' S ∩ {z | e (p z) = z.2}) := by
    ext x
    have hx : h x = (e.symm x).2 := by simpa using he (e.symm x)
    constructor
    · intro hy
      have q : p ((e.symm x).1, x) = e.symm x := Prod.ext rfl hx
      exact ⟨((e.symm x).1, x), ⟨show p ((e.symm x).1, x) ∈ S from q.symm ▸ (show e.symm x ∈ S from hy),
        (congrArg e q).trans (e.apply_symm_apply x)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzx⟩, rfl⟩
      have q : e.symm z.2 = p z := (congrArg e.symm (Eq.symm hzx)).trans (e.symm_apply_apply _)
      exact show e.symm z.2 ∈ S from q.symm ▸ (show p z ∈ S from hz)
  rw [eq]
  exact compact_projection_closed _ ((hs.preimage cp).inter (isClosed_eq (ce.comp cp) continuous_snd))

/-- Glue along a finite closed cover of the reference fiber, keeping
the entire height interval as a parameter. -/
theorem continuous_parameter_paste {K X T ι : Type} [TopologicalSpace K]
    [TopologicalSpace X] [TopologicalSpace T] [Finite ι]
    (A : ι → Set K) (ha : ∀ i, IsClosed (A i)) (cover : ∀ x, ∃ i, x ∈ A i)
    (f : K × T → X) (hf : ∀ i, Continuous (fun z : A i × T => f (z.1.val, z.2))) :
    Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  let V := fun i => {z : K × T | z.1 ∈ A i}
  have hv (i) : IsClosed (V i) := (ha i).preimage continuous_fst
  have aux (i) : IsClosed (V i ∩ f ⁻¹' S) := by
    let j : V i → A i × T := fun z => (⟨z.val.1, z.property⟩, z.val.2)
    have cj : Continuous j := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)
    have c : Continuous (fun z : V i => f z.val) := (hf i).comp cj
    have eq : V i ∩ f ⁻¹' S = Subtype.val '' ((fun z : V i => f z.val) ⁻¹' S) := by
      ext z
      exact ⟨fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩, fun ⟨w, hw, he⟩ =>
        he ▸ (show w.val ∈ V i ∩ f ⁻¹' S from ⟨w.property, hw⟩)⟩
    rw [eq]
    exact (hv i).isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage c)
  have eq : f ⁻¹' S = ⋃ i, V i ∩ f ⁻¹' S := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := cover z.1
      exact mem_iUnion.mpr ⟨i, hi, hz⟩
    · intro hz
      obtain ⟨_, h⟩ := mem_iUnion.mp hz
      exact h.2
  rw [eq]
  exact isClosed_iUnion_of_finite aux

variable {E : Type} [NormedAddCommGroup E] {Y : Set E} {R : ℝ}

theorem norm_level_compact [ProperSpace E] (hy : IsClosed Y) (R : ℝ) :
    IsCompact (normLevel Y R) := by
  have eq : normLevel Y R = Y ∩ Metric.sphere 0 R := by
    ext x
    simp [normLevel]
  rw [eq]
  exact (isCompact_sphere (0 : E) R).inter_left hy

theorem norm_end_homeomorph (hk : IsCompact (normLevel Y R))
    (e : normLevel Y R × Ici R ≃ normEnd Y R) (ht : ∀ z, ‖(e z).val.val‖ = z.2.val)
    (ce : Continuous e) :
    ∃ u : normEnd Y R ≃ₜ normLevel Y R × Ici R, ∀ z, (u z).2.val = ‖z.val.val‖ := by
  let := isCompact_iff_compactSpace.mp hk
  let h : C(normEnd Y R, Ici R) := ⟨fun x => ⟨‖x.val.val‖, x.property⟩,
    ((continuous_subtypeVal.comp continuous_subtypeVal).norm).subtype_mk _⟩
  have c := compact_parameter_inverse e h (fun p => Subtype.ext (ht p)) ce
  let u : normEnd Y R ≃ₜ normLevel Y R × Ici R :=
    { toEquiv := e.symm, continuous_toFun := c, continuous_invFun := ce }
  refine ⟨u, fun z => ?_⟩
  have eq := ht (e.symm z)
  rw [e.apply_symm_apply] at eq
  exact eq.symm

/-- Finite high norm levels suffice for an actual product at infinity,
without a closedness assumption on the semialgebraic set. -/
theorem finite_level_product_end {n : ℕ} {S : Set (Fin n → ℝ)} (hs : IsSemialgebraic S)
    (a : ℝ) (hfin : ∀ r ≥ a, (normLevel S r).Finite) :
    ∃ R ≥ a, ∃ u : normEnd S R ≃ₜ normLevel S R × Ici R,
      ∀ z, (u z).2.val = ‖z.val.val‖ := by
  obtain ⟨R, ha, e, ht, _, P, hf, _, he, hc⟩ := norm_end_coordinates hs a
  have hk := hfin R ha
  let : Fintype P := hf.fintype
  let A := fun i : P => {x : normLevel S R | x.val ∈ i.val}
  let : Fintype (normLevel S R) := hk.fintype
  have closed (i : P) : IsClosed (A i) := (Set.toFinite (A i)).isClosed
  have cover (x : normLevel S R) : ∃ i, x ∈ A i := by
    have hm : x.val ∈ ⋃₀ P := he.symm ▸ x.property.1
    obtain ⟨U, hu, hx⟩ := mem_sUnion.mp hm
    exact ⟨⟨U, hu⟩, hx⟩
  exact ⟨R, ha, norm_end_homeomorph hk.isCompact e ht
    (continuous_parameter_paste A closed cover e (fun i => hc i.val i.property))⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.compact_parameter_inverse
#print axioms KingDimcaExperiment.continuous_parameter_paste
#print axioms KingDimcaExperiment.norm_level_compact
#print axioms KingDimcaExperiment.norm_end_homeomorph
#print axioms KingDimcaExperiment.finite_level_product_end
