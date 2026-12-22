import CoreHeight
import CompactTriangulationReduction

/-! Section 2.1. Construct a closed semialgebraic model of the orbit quotient.
The conditional triangulation argument here is separate from the compact
domination proof of `stable_quotient_realization` in `KingDimcaProof`. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerCanonicalStableOrbit TauCeti

variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "Q" => space s t d θ
local notation "P" => realProject s t d θ
local notation "H" => coreHeight s t d θ

theorem semialgebraic_closed_embedding :
    ∃ J : Type, ∃ _ : Fintype J, ∃ e : Q → J → ℝ, Topology.IsClosedEmbedding e ∧
      IsSemialgebraic (range e) ∧ ∃ f : (I → ℝ) → J → ℝ,
        IsSemialgebraicOn f S ∧ ∀ x : S, f x.val = e (P x) := by
  obtain ⟨J, hJ, f, hf, hc, he⟩ := semialgebraic_orbit_separator s t d θ
  have hp : Topology.IsQuotientMap P :=
    (isOpenQuotientMap_project s t d θ).isQuotientMap.comp
      (stableRealHomeomorph s t d θ).isQuotientMap
  let u := fun y : Q => f (hp.surjective y).choose.val
  have hu (x : S) : u (P x) = f x.val := (he _ _).mpr (hp.surjective (P x)).choose_spec
  have huc : Continuous u := by
    apply hp.continuous_iff.mpr
    rw [show u ∘ P = (S).domRestrict f from funext hu]
    exact continuousOn_iff_continuous_domRestrict.mp hc
  let e : Q → Unit ⊕ J → ℝ := fun y => Sum.elim (fun _ => H y) (u y)
  have hcont : Continuous e := by
    apply continuous_pi
    intro i
    cases i with
    | inl _ => exact continuous_coreHeight s t d θ
    | inr i => exact (continuous_apply i).comp huc
  have hproper : IsProperMap e := isProperMap_of_comp_of_t2 hcont
    (continuous_apply (Sum.inl () : Unit ⊕ J)) (proper_coreHeight s t d θ)
  have hinj : Function.Injective e := by
    intro x y h
    obtain ⟨a, rfl⟩ := hp.surjective x
    obtain ⟨b, rfl⟩ := hp.surjective y
    have hab : u (P a) = u (P b) := funext fun i => congrFun h (.inr i)
    rw [hu, hu] at hab
    exact (he a b).mp hab
  let g := fun x => Sum.elim (fun _ : Unit => realHeight s t d θ x) (f x)
  have hg : IsSemialgebraicOn g S := (realHeight_semi s t d θ).sumElim hf
  have hge (x : S) : g x.val = e (P x) := by
    unfold g e
    rw [realHeight_val, hu]
  refine ⟨Unit ⊕ J, inferInstance, e,
    .of_continuous_injective_isClosedMap hcont hinj hproper.isClosedMap, ?_, g, hg, hge⟩
  convert hg.isSemialgebraic_image using 1
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hp.surjective y
    exact ⟨x.val, x.property, hge x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨P ⟨x, hx⟩, (hge ⟨x, hx⟩).symm⟩

theorem semialgebraic_quotient :
    ∃ J : Type, ∃ _ : Fintype J, ∃ Y : Set (J → ℝ),
      IsClosed Y ∧ IsSemialgebraic Y ∧ Nonempty ((Q) ≃ₜ Y) := by
  obtain ⟨J, hJ, e, he, hy, _⟩ := semialgebraic_closed_embedding s t d θ
  exact ⟨J, hJ, range e, he.isClosed_range, hy, ⟨he.toIsEmbedding.toHomeomorph⟩⟩

/-- A compatible compact triangulation input for a pair of semialgebraic sets.
Only the finiteness of the selected faces is needed. -/
def CompactPairTriangulation : Prop :=
  ∀ (J : Type) [Fintype J] (Z B : Set (J → ℝ)), IsCompact Z → IsSemialgebraic Z →
    IsSemialgebraic B → B ⊆ Z →
    ∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
      (G : Set (Finset (Fin n → ℝ))) (C : Set (Fin n → ℝ)) (e : C ≃ₜ Z),
      G.Finite ∧ G ⊆ K.faces ∧ (⋃ T ∈ G, openGeometricSimplex T) ⊆ C ∧
      ∀ x : C, x.val ∈ (⋃ T ∈ G, openGeometricSimplex T) ↔ (e x).val ∈ B

theorem realization_of_compactPairTriangulation (h : CompactPairTriangulation)
    (D : KroneckerPublishedModuli.Datum) :
    Nonempty (KroneckerScopedRealization.Realization D) := by
  obtain ⟨J, hJ, Y, _, hy, ⟨e⟩⟩ :=
    semialgebraic_quotient D.source D.target D.dimension D.weight
  obtain ⟨n, K, G, C, u, hg, hk, hc, hu⟩ := h J (compactEnvelope J Y) (boundedImage J Y)
    (isCompact_compactEnvelope J Y) (compactEnvelope_isSemialgebraic J hy)
    (boundedImage_isSemialgebraic J hy) subset_closure
  exact ⟨realizationOfFiniteGeometricTriangulation D K G hg hk
    (e.trans (homeomorphOfCompactCompatibleTriangulation Y G C hc u hu))⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.semialgebraic_closed_embedding
#print axioms KingDimcaExperiment.semialgebraic_quotient
#print axioms KingDimcaExperiment.realization_of_compactPairTriangulation
