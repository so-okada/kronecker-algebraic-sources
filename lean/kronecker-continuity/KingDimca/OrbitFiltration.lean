import PolynomialDrop

/-!
# Filtration by orbits

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerCanonicalStableOrbit

theorem relative_dense_patch {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {f : X → Y} (hf : Continuous f) {T : Set X} (ht : IsSigmaCompact T)
    (hi : InjOn f T) (hs : f '' T = univ) {F : Set Y} (hc : IsClosed F)
    {U : Set Y} (hu : IsOpen U) (hne : (F ∩ U).Nonempty) :
    ∃ y ∈ F ∩ U, y ∉ f '' closure (closure (T ∩ f ⁻¹' F) \ T) := by
  let : LocallyCompactSpace F := hc.locallyCompactSpace
  obtain ⟨K, hk, he⟩ := ht
  have hsub (n : ℕ) : K n ⊆ T := he ▸ subset_iUnion K n
  have hcov : (⋃ n, f '' K n) = univ := by rw [← image_iUnion, he, hs]
  let C (n : ℕ) := (Subtype.val : F → Y) ⁻¹' (f '' K n)
  have hd : Dense (⋃ n, interior (C n)) := by
    apply dense_iUnion_interior_of_closed
    · exact fun n => ((hk n).image hf).isClosed.preimage continuous_subtypeVal
    · unfold C
      rw [← preimage_iUnion, hcov, preimage_univ]
  obtain ⟨x, hx, hxu⟩ := hne
  obtain ⟨y, hy, hm⟩ := mem_closure_iff.mp (hd ⟨x, hx⟩)
    ((Subtype.val : F → Y) ⁻¹' U) (hu.preimage continuous_subtypeVal) hxu
  obtain ⟨n, hn⟩ := mem_iUnion.mp hm
  obtain ⟨W, hw, heq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_interior : IsOpen (interior (C n)))
  have hyw : y.val ∈ W := show y ∈ (Subtype.val : F → Y) ⁻¹' W by rwa [heq]
  refine ⟨y.val, ⟨y.property, hy⟩, ?_⟩
  rintro ⟨z, hz, hz'⟩
  have hcl : closure (T ∩ f ⁻¹' F) ⊆ K n ∪ (f ⁻¹' W)ᶜ := by
    apply closure_minimal _ ((hk n).isClosed.union (hw.preimage hf).isClosed_compl)
    rintro w ⟨htw, hfw⟩
    by_cases h : f w ∈ W
    · have hmem : (⟨f w, hfw⟩ : F) ∈ interior (C n) := by rw [← heq]; exact h
      obtain ⟨v, hv, hev⟩ := interior_subset hmem
      exact Or.inl (hi (hsub n hv) htw hev ▸ hv)
    · exact Or.inr h
  obtain ⟨w, hw', hcw, hnw⟩ := mem_closure_iff.mp hz _ (hw.preimage hf)
    (show f z ∈ W by rwa [hz'])
  exact hnw (hsub n ((hcl hcw).resolve_right (fun h => h hw')))

variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "R" => realStableOrbitLocus s t d θ
local notation "Q" => space s t d θ
local notation "P" => realProject s t d θ
local notation "T" => (Subtype.val : S → I → ℝ) ⁻¹' stableTransversal s t d θ

def orbitLift (F : Set Q) := (Subtype.val : S → I → ℝ) '' (P ⁻¹' F)

def nextOrbits (F : Set Q) := P '' closure (closure ((T) ∩ P ⁻¹' F) \ (T))

local notation "N" => nextOrbits s t d θ
local notation "L" => orbitLift s t d θ

theorem project_real_continuous : Continuous P :=
  (project_continuous s t d θ).comp (stableRealHomeomorph s t d θ).continuous

theorem next_closed (F : Set Q) : IsClosed (N F) := by
  apply transversal_closed_image
  · exact isClosed_closure
  · exact closure_minimal (sdiff_subset.trans (closure_mono inter_subset_left)) isClosed_closure

theorem next_subset {F : Set Q} (hc : IsClosed F) : N F ⊆ F := by
  have hp := hc.preimage (project_real_continuous s t d θ)
  exact image_subset_iff.mpr (closure_minimal
    (sdiff_subset.trans (closure_minimal inter_subset_right hp)) hp)

theorem lift_closure {C : Set S}
    (h : TauCeti.IsSemialgebraic ((Subtype.val : S → I → ℝ) '' C)) :
    TauCeti.IsSemialgebraic ((Subtype.val : S → I → ℝ) '' closure C) := by
  convert (realStableLocus_isSemialgebraic s t d θ).inter h.closure using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, closure_subtype.mp hx⟩
  · rintro ⟨hy, hz⟩
    exact ⟨⟨y, hy⟩, closure_subtype.mpr hz, rfl⟩

theorem next_semi {F : Set Q} (h : TauCeti.IsSemialgebraic (L F)) :
    TauCeti.IsSemialgebraic (L (N F)) := by
  let C := closure ((T) ∩ P ⁻¹' F)
  let D := closure (C \ (T))
  have hc : TauCeti.IsSemialgebraic ((Subtype.val : S → I → ℝ) '' C) := by
    apply lift_closure
    rw [inter_comm, image_inter_preimage]
    exact h.inter (stableTransversal_semi s t d θ)
  have hd : TauCeti.IsSemialgebraic ((Subtype.val : S → I → ℝ) '' D) := by
    apply lift_closure
    rw [Set.sdiff_eq, ← preimage_compl, image_inter_preimage]
    exact hc.inter (stableTransversal_semi s t d θ).compl
  have hr := (realStableOrbitLocus_isSemialgebraic s t d θ).inter (hd.preimage_comp Sum.inr)
  convert hr.compl.setOf_forall_sumElim.compl using 1
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨u, ⟨v, hv, he⟩, rfl⟩
    exact ⟨v.val, (realFiber_iff s t d θ u v.val).mpr ⟨v.property, he.symm⟩, v, hv, rfl⟩
  · rintro ⟨y, hy, v, hv, he⟩
    change v.val = y at he
    subst y
    let u : S := ⟨x, hy.choose⟩
    obtain ⟨_, heq⟩ := (realFiber_iff s t d θ u v.val).mp hy
    exact ⟨u, ⟨v, hv, heq.symm⟩, rfl⟩

#print axioms KingDimcaExperiment.relative_dense_patch
#print axioms KingDimcaExperiment.next_closed
#print axioms KingDimcaExperiment.next_subset
#print axioms KingDimcaExperiment.next_semi

theorem next_drop {F : Set Q} (hc : IsClosed F) (hs : TauCeti.IsSemialgebraic (L F))
    (hn : F.Nonempty) : vanishing (L F) < vanishing (L (N F)) := by
  let := stableOrbit_t2Space s t d θ
  let := stableOrbit_locallyCompactSpace s t d θ
  have hne : (L F).Nonempty := by
    obtain ⟨y, hy⟩ := hn
    obtain ⟨x, rfl⟩ := ((project_surjective s t d θ).comp
      (stableRealHomeomorph s t d θ).surjective) y
    exact ⟨x.val, x, hy, rfl⟩
  apply vanishing_strict (next_semi s t d θ hs) hne
    (image_mono (preimage_mono (next_subset s t d θ hc)))
  rintro U hu ⟨_, ⟨x, hx, rfl⟩, hxu⟩
  have hop : IsOpenMap P :=
    (isOpen_project s t d θ).comp (stableRealHomeomorph s t d θ).isOpenMap
  let W := (Subtype.val : S → I → ℝ) ⁻¹' U
  have hw : IsOpen (P '' W) := hop W (hu.preimage continuous_subtypeVal)
  obtain ⟨_, ⟨hz, z, hzu, rfl⟩, hnot⟩ :=
    relative_dense_patch (project_real_continuous s t d θ) (transversal_sigma s t d θ)
      (transversal_injective s t d θ) (transversal_surjects s t d θ)
      hc hw ⟨P x, hx, x, hxu, rfl⟩
  refine ⟨z.val, ⟨⟨z, hz, rfl⟩, hzu⟩, ?_⟩
  rintro ⟨v, hv, he⟩
  have hvz : v = z := Subtype.ext he
  exact hnot (hvz ▸ (show P v ∈ N F from hv))

theorem orbit_induction (M : Set Q → Prop) (empty : M ∅)
    (step : ∀ F, IsClosed F → TauCeti.IsSemialgebraic (L F) → F.Nonempty →
      M (N F) → M F) (F : Set Q) (hc : IsClosed F) (hs : TauCeti.IsSemialgebraic (L F)) :
    M F := by
  have hw : WellFounded (fun A B : Set Q => vanishing (L B) < vanishing (L A)) :=
    InvImage.wf L vanishing_wf
  induction F using hw.induction with
  | h F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hn
    · exact empty
    · exact step F hc hs hn (ih (N F) (next_drop s t d θ hc hs hn)
        (next_closed s t d θ F) (next_semi s t d θ hs))

theorem filtration_terminates : ∃ n : ℕ, (N)^[n] univ = ∅ := by
  apply orbit_induction s t d θ (fun F => ∃ n : ℕ, (N)^[n] F = ∅)
    ⟨0, rfl⟩ _ univ isClosed_univ
  · unfold orbitLift
    rw [preimage_univ, image_univ, Subtype.range_coe]
    exact realStableLocus_isSemialgebraic s t d θ
  · rintro F _ _ _ ⟨n, hn⟩
    exact ⟨n+1, by rw [Function.iterate_succ_apply, hn]⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.next_drop
#print axioms KingDimcaExperiment.orbit_induction
#print axioms KingDimcaExperiment.filtration_terminates
