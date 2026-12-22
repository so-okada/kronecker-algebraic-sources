import CoordinateExtension
import OrbitFiltration

/-!
# Semialgebraic orbit relations

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerCanonicalStableOrbit TauCeti
variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "Q" => space s t d θ
local notation "P" => realProject s t d θ
local notation "T" => (Subtype.val : S → I → ℝ) ⁻¹' stableTransversal s t d θ
local notation "N" => nextOrbits s t d θ
local notation "L" => orbitLift s t d θ

theorem mem_lift (F : Set Q) (x : S) : x.val ∈ L F ↔ P x ∈ F := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (show y = x from Subtype.ext he) ▸ (show P y ∈ F from hy)
  · exact fun h => ⟨x, h, rfl⟩

theorem lift_subset (F : Set Q) : L F ⊆ S := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

theorem lift_relClosed {F : Set Q} (hc : IsClosed F) : S ∩ closure (L F) ⊆ L F := by
  rintro x ⟨hx, hz⟩
  have h : (⟨x, hx⟩ : S) ∈ closure (P ⁻¹' F) := closure_subtype.mpr hz
  rw [(hc.preimage (project_real_continuous s t d θ)).closure_eq] at h
  exact ⟨⟨x, hx⟩, h, rfl⟩

open scoped Classical in
def selectReal (x : I → ℝ) : I → ℝ :=
  if h : x ∈ S then orbitRepresentative s t d θ ⟨x, h⟩ else x

local notation "r" => selectReal s t d θ

theorem selectReal_spec (x : S) :
    ∃ y : S, y.val = r x.val ∧ y ∈ (T) ∧ P x = P y := by
  obtain ⟨h, ht⟩ := orbitRepresentative_spec s t d θ x
  obtain ⟨hy, he⟩ := (realFiber_iff s t d θ x _).mp h
  exact ⟨⟨_, hy⟩, by simp [selectReal, x.property], ht, he⟩

theorem selectReal_semi : IsSemialgebraicOn r S := by
  rw [isSemialgebraicOn_iff_graph]
  convert orbitRepresentative_graph s t d θ using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, by simpa [selectReal, hx] using he⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, by simpa [selectReal, hx] using he⟩

theorem selectReal_eq (x y : S) : r x.val = r y.val ↔ P x = P y := by
  simpa [selectReal, x.property, y.property] using orbitRepresentative_eq_iff s t d θ x y

variable {J : Type}

theorem continuous_on_layer {F : Set Q} {g : (I → ℝ) → J → ℝ}
    (hg : ContinuousOn g S)
    (hi : ∀ x y : S, P x ∈ N F → P x = P y → g x.val = g y.val) :
    ContinuousOn (g ∘ r) (L F) := by
  let C := closure ((T) ∩ P ⁻¹' F)
  let j : L F → S := fun x => ⟨x.val, lift_subset s t d θ F x.property⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  have hconst (w : S) (hw : w ∈ C) (x : S) (he : P w = P x) :
      g w.val = g (r x.val) := by
    obtain ⟨y, hy, ht, hp⟩ := selectReal_spec s t d θ x
    rw [← hy]
    by_cases h : w ∈ (T)
    · rw [transversal_injective s t d θ h ht (he.trans hp)]
    exact hi w y ⟨w, subset_closure ⟨hw, h⟩, rfl⟩ (he.trans hp)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro B hb
  have hclosed := transversal_closed_image s t d θ
    (show IsClosed (C ∩ ((S).domRestrict g) ⁻¹' B) from isClosed_closure.inter
      (hb.preimage (continuousOn_iff_continuous_domRestrict.mp hg)))
    (inter_subset_left.trans (closure_mono inter_subset_left))
  convert hclosed.preimage ((project_real_continuous s t d θ).comp hj) using 1
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, ht, hp⟩ := selectReal_spec s t d θ (j z)
    have hm : P (j z) ∈ F := (mem_lift s t d θ F (j z)).mp z.property
    refine ⟨y, ⟨subset_closure ⟨ht, show P y ∈ F by rwa [← hp]⟩, ?_⟩, hp.symm⟩
    change g y.val ∈ B
    rw [hy]
    exact hz
  · rintro ⟨w, ⟨hw, hh⟩, he⟩
    change g (r (j z).val) ∈ B
    rw [← hconst w hw (j z) he]
    exact hh

#print axioms KingDimcaExperiment.lift_relClosed
#print axioms KingDimcaExperiment.selectReal_semi
#print axioms KingDimcaExperiment.continuous_on_layer

def SemiSeparates (F : Set Q) : Prop :=
  ∃ J : Type, ∃ _ : Fintype J, ∃ f : (I → ℝ) → J → ℝ,
    IsSemialgebraicOn f (L F) ∧ ContinuousOn f (L F) ∧
    ∀ x y : S, P x ∈ F → P y ∈ F → (f x.val = f y.val ↔ P x = P y)

theorem semi_step {F : Set Q} (hF : IsSemialgebraic (L F))
    (ih : SemiSeparates s t d θ (N F)) : SemiSeparates s t d θ F := by
  obtain ⟨J, hJ, f, hf, hf', he⟩ := ih
  have hs := realStableLocus_isSemialgebraic s t d θ
  have ha := next_semi s t d θ hF
  have hc := lift_relClosed s t d θ (next_closed s t d θ F)
  obtain ⟨u, hu, hu', hui⟩ := extend_coordinates hs ha hc hf hf'
  obtain ⟨v, hv, hv', hvi⟩ := collapse_coordinates hs ha hc
  let g := fun x => Sum.elim (v x) (u x)
  have hg : IsSemialgebraicOn g S := hv.sumElim hu
  have hgc : ContinuousOn g S := by
    apply continuousOn_pi.mpr
    intro i
    cases i with
    | inl i => exact continuousOn_pi.mp hv' i
    | inr i => exact continuousOn_pi.mp hu' i
  have hinv (x y : S) (hx : P x ∈ N F) (hxy : P x = P y) : g x.val = g y.val := by
    have hy : P y ∈ N F := hxy ▸ hx
    have hx' := (mem_lift s t d θ (N F) x).mpr hx
    have hy' := (mem_lift s t d θ (N F) y).mpr hy
    have h₁ := (hvi x.val x.property y.val y.property).mpr (Or.inr ⟨hx', hy'⟩)
    have h₂ := (hui x.val hx' y.val hy').mpr ((he x y hx hy).mpr hxy)
    unfold g
    rw [h₁, h₂]
  have hmaps : MapsTo r (L F) S := by
    rintro _ ⟨x, _, rfl⟩
    obtain ⟨y, hy, _, _⟩ := selectReal_spec s t d θ x
    rw [← hy]
    exact y.property
  refine ⟨(Unit ⊕ I) ⊕ J, inferInstance, g ∘ r, hg.comp
    ((selectReal_semi s t d θ).mono hF (lift_subset s t d θ F)) hmaps,
    continuous_on_layer s t d θ hgc hinv, ?_⟩
  intro x y _ _
  constructor
  · intro h
    obtain ⟨a, ha', _, hxa⟩ := selectReal_spec s t d θ x
    obtain ⟨b, hb', _, hyb⟩ := selectReal_spec s t d θ y
    change g (r x.val) = g (r y.val) at h
    rw [← ha', ← hb'] at h
    rw [hxa, hyb]
    have hvab : v a.val = v b.val := funext fun i => congrFun h (.inl i)
    rcases (hvi a.val a.property b.val b.property).mp hvab with hab | ⟨hm, hn⟩
    · exact congrArg P (Subtype.ext hab)
    have huab : u a.val = u b.val := funext fun i => congrFun h (.inr i)
    exact (he a b ((mem_lift s t d θ _ a).mp hm) ((mem_lift s t d θ _ b).mp hn)).mp
      ((hui a.val hm b.val hn).mp huab)
  · exact fun h => congrArg g ((selectReal_eq s t d θ x y).mpr h)

theorem semialgebraic_orbit_separator :
    ∃ J : Type, ∃ _ : Fintype J, ∃ f : (I → ℝ) → J → ℝ,
      IsSemialgebraicOn f S ∧ ContinuousOn f S ∧
      ∀ x y : S, f x.val = f y.val ↔ P x = P y := by
  have hl : L univ = S := by
    unfold orbitLift
    rw [preimage_univ, image_univ, Subtype.range_coe]
  have h : SemiSeparates s t d θ univ := by
    refine orbit_induction s t d θ (SemiSeparates s t d θ) ?_
      (fun _ _ hs _ ih => semi_step s t d θ hs ih) univ isClosed_univ ?_
    · have h0 : L ∅ = ∅ := by simp [orbitLift]
      refine ⟨Unit, inferInstance, fun _ => 0, isSemialgebraicOn_const _ ?_,
        continuousOn_const, fun _ _ h => h.elim⟩
      rw [h0]
      exact TauCeti.isSemialgebraic_empty
    · rw [hl]
      exact realStableLocus_isSemialgebraic s t d θ
  obtain ⟨J, hJ, f, hf, hc, he⟩ := h
  rw [hl] at hf hc
  exact ⟨J, hJ, f, hf, hc, fun x y => he x y (mem_univ _) (mem_univ _)⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.semi_step
#print axioms KingDimcaExperiment.semialgebraic_orbit_separator
