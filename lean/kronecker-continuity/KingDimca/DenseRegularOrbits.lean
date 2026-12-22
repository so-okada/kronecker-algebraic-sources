import ExceptionalEmbedding
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Density of regular orbits

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerCanonicalStableOrbit

theorem sigma_union {X : Type} [TopologicalSpace X] {A B : Set X}
    (ha : IsSigmaCompact A) (hb : IsSigmaCompact B) : IsSigmaCompact (A ∪ B) := by
  let F : Bool → Set X := fun i => if i then B else A
  have h : ∀ i, IsSigmaCompact (F i) := by
    intro i
    cases i
    · exact ha
    · exact hb
  convert isSigmaCompact_iUnion F h using 1
  ext x
  rw [mem_iUnion]
  constructor
  · rintro (hx | hx)
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  · rintro ⟨i, hi⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi

theorem sigma_inter {X : Type} [TopologicalSpace X] [T2Space X] {A B : Set X}
    (ha : IsSigmaCompact A) (hb : IsSigmaCompact B) : IsSigmaCompact (A ∩ B) := by
  obtain ⟨K, hk, rfl⟩ := ha
  obtain ⟨L, hl, rfl⟩ := hb
  rw [iUnion_inter]
  apply isSigmaCompact_iUnion
  intro n
  rw [inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun m => (hk n).inter_right (hl m).isClosed

theorem semi_sigma {σ : Type} [Fintype σ] {A : Set (σ → ℝ)}
    (ha : TauCeti.IsSemialgebraic A) : IsSigmaCompact A := by
  have ho {U : Set (σ → ℝ)} (h : IsOpen U) : IsSigmaCompact U := by
    let : LocallyCompactSpace U := h.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hc {C : Set (σ → ℝ)} (h : IsClosed C) : IsSigmaCompact C :=
    isSigmaCompact_univ.of_isClosed_subset h (subset_univ _)
  suffices IsSigmaCompact A ∧ IsSigmaCompact Aᶜ from this.1
  refine TauCeti.IsSemialgebraic.induction
    (motive := fun C => IsSigmaCompact C ∧ IsSigmaCompact Cᶜ) ?_ ?_ ?_ ?_ ha
  · intro p
    have h := isClosed_eq p.continuous_eval (continuous_const (y := (0 : ℝ)))
    exact ⟨hc h, ho h.isOpen_compl⟩
  · intro p
    have h := isOpen_lt (continuous_const (y := (0 : ℝ))) p.continuous_eval
    exact ⟨ho h, hc h.isClosed_compl⟩
  · intro s _ ih
    exact ⟨ih.2, by simpa using ih.1⟩
  · intro s t _ _ ih jh
    exact ⟨sigma_union ih.1 jh.1, by rw [compl_union]; exact sigma_inter ih.2 jh.2⟩

/-- Over a dense family of open sets the closure adds no points. -/
theorem dense_singleton_region {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [BaireSpace Y] {f : X → Y} (hf : Continuous f)
    {T : Set X} (ht : IsSigmaCompact T) (hi : InjOn f T) (hs : f '' T = univ) :
    Dense {y | ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ closure T ∩ f ⁻¹' U ⊆ T} := by
  obtain ⟨K, hk, he⟩ := ht
  have hsub (n : ℕ) : K n ⊆ T := he ▸ subset_iUnion K n
  have hcov : (⋃ n, f '' K n) = univ := by rw [← image_iUnion, he, hs]
  apply (dense_iUnion_interior_of_closed (fun n => ((hk n).image hf).isClosed) hcov).mono
  intro y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  let U := interior (f '' K n)
  refine ⟨U, isOpen_interior, hn, ?_⟩
  have hcl : closure T ⊆ K n ∪ (f ⁻¹' U)ᶜ := by
    apply closure_minimal _ ((hk n).isClosed.union (isOpen_interior.preimage hf).isClosed_compl)
    intro x hx
    by_cases h : f x ∈ U
    · obtain ⟨z, hz, heq⟩ := interior_subset h
      exact Or.inl (hi (hsub n hz) hx heq ▸ hz)
    · exact Or.inr h
  exact fun _ hx => hsub n ((hcl hx.1).resolve_right (fun h => h hx.2))


#print axioms KingDimcaExperiment.semi_sigma
#print axioms KingDimcaExperiment.dense_singleton_region

variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "T" => stableTransversal s t d θ
local notation "R" => realStableOrbitLocus s t d θ
local notation "K" => closureTransversal s t d θ
local notation "P" => realProject s t d θ
local notation "H" => (Subtype.val : S → I → ℝ) ⁻¹' T
local notation "p" => closureProjection s t d θ

theorem transversal_sigma : IsSigmaCompact (H) := by
  rw [Subtype.isSigmaCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.mpr (stableTransversal_subset s t d θ)]
  exact semi_sigma (stableTransversal_semi s t d θ)

theorem transversal_injective : InjOn P (H) := by
  intro x hx y hy he
  exact Subtype.ext ((stableTransversal_unique s t d θ x).unique
    ⟨(realFiber_iff s t d θ x _).mpr ⟨x.property, rfl⟩, hx⟩
    ⟨(realFiber_iff s t d θ x _).mpr ⟨y.property, he⟩, hy⟩)

theorem transversal_surjects : P '' (H) = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := ((project_surjective s t d θ).comp
    (stableRealHomeomorph s t d θ).surjective) y
  obtain ⟨z, hz, ht⟩ := (stableTransversal_unique s t d θ x).exists
  obtain ⟨hs, he⟩ := (realFiber_iff s t d θ x z).mp hz
  exact ⟨⟨z, hs⟩, ht, he.symm⟩

theorem regular_orbits_dense : Dense (exceptionalOrbits s t d θ)ᶜ := by
  let := stableOrbit_t2Space s t d θ
  let := stableOrbit_locallyCompactSpace s t d θ
  have hp : Continuous P :=
    (project_continuous s t d θ).comp (stableRealHomeomorph s t d θ).continuous
  apply (dense_singleton_region hp (transversal_sigma s t d θ)
    (transversal_injective s t d θ) (transversal_surjects s t d θ)).mono
  rintro y ⟨U, hu, hy, ht⟩ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, he⟩ := (exceptionalSet_iff s t d θ x).mp hx
  have hm : z.val ∈ closure ((Subtype.val : S → I → ℝ) ⁻¹' (K ∩ (T)ᶜ)) := by
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.mpr]
    · exact hz
    · rintro _ ⟨⟨w, _, rfl⟩, _⟩
      exact w.property
  have hzu : P z.val ∈ U := show p z ∈ U by rwa [he]
  obtain ⟨w, hw, hk, hn⟩ := mem_closure_iff.mp hm (P ⁻¹' U) (hu.preimage hp) hzu
  obtain ⟨v, hv, hev⟩ := hk
  have hvw : v = w := Subtype.ext hev
  exact hn (ht ⟨hvw ▸ hv, hw⟩)

theorem exceptionalOrbits_nowhereDense : IsNowhereDense (exceptionalOrbits s t d θ) := by
  rw [IsNowhereDense, (exceptionalOrbits_closed s t d θ).closure_eq,
    interior_eq_empty_iff_dense_compl]
  exact regular_orbits_dense s t d θ

end KingDimcaExperiment
#print axioms KingDimcaExperiment.transversal_sigma
#print axioms KingDimcaExperiment.transversal_injective
#print axioms KingDimcaExperiment.transversal_surjects
#print axioms KingDimcaExperiment.regular_orbits_dense
#print axioms KingDimcaExperiment.exceptionalOrbits_nowhereDense
