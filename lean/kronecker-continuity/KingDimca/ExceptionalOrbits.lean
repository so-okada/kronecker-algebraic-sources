import Mathlib.Topology.MetricSpace.HausdorffDistance
import TransversalTopology

/-!
# Exceptional orbits

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerCanonicalStableOrbit

variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "T" => stableTransversal s t d θ
local notation "K" => closureTransversal s t d θ
local notation "L" => closure ((Subtype.val : S → I → ℝ) ⁻¹' T)
local notation "p" => closureProjection s t d θ
local notation "E" => closureOrbitRelation s t d θ

def exceptionalSet : Set (I → ℝ) :=
  {x | ∃ y, Sum.elim x y ∈ E ∧ y ∈ closure (K ∩ (T)ᶜ)}

local notation "B" => exceptionalSet s t d θ

theorem exceptionalSet_semi : TauCeti.IsSemialgebraic B := by
  have hc := ((closureTransversal_semi s t d θ).inter (stableTransversal_semi s t d θ).compl).closure
  have h := ((closureOrbitRelation_semi s t d θ).inter (hc.preimage_comp Sum.inr))
  convert h.compl.setOf_forall_sumElim.compl using 1
  ext x
  simp [exceptionalSet, Function.comp_def]

theorem exceptionalSet_iff (x : L) :
    x.val.val ∈ B ↔ p x ∈ p '' {y : L | y.val.val ∈ closure (K ∩ (T)ᶜ)} := by
  constructor
  · rintro ⟨z, hz, hc⟩
    have hk : z ∈ K := hz.2.2
    obtain ⟨w, hw, rfl⟩ := hk
    exact ⟨⟨w, hw⟩, hc, ((closureOrbitRelation_iff s t d θ x ⟨w, hw⟩).mp hz).symm⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨y.val.val, (closureOrbitRelation_iff s t d θ x y).mpr he.symm, hy⟩

theorem exceptionalSet_closed : IsClosed {x : L | x.val.val ∈ B} := by
  have hc : Continuous (fun x : L => x.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  simp only [exceptionalSet_iff]
  exact ((closureProjection_closed s t d θ) _ (isClosed_closure.preimage hc)).preimage
    (closureProjection_proper s t d θ).continuous

theorem regular_mem_transversal (x : L) (hx : x.val.val ∉ B) : x.val.val ∈ T := by
  by_contra h
  exact hx ⟨x.val.val, (closureOrbitRelation_iff s t d θ x x).mpr rfl,
    subset_closure ⟨⟨x.val, x.property, rfl⟩, h⟩⟩

theorem regular_fiber_singleton (x y : L) (hx : x.val.val ∉ B) (he : p x = p y) :
    x = y := by
  have hy : y.val.val ∉ B := by rwa [exceptionalSet_iff, ← he, ← exceptionalSet_iff]
  apply Subtype.ext
  apply Subtype.ext
  exact (stableTransversal_unique s t d θ x.val).unique
    ⟨(realFiber_iff s t d θ x.val _).mpr ⟨x.val.property, rfl⟩,
      regular_mem_transversal s t d θ x hx⟩
    ⟨(realFiber_iff s t d θ x.val _).mpr ⟨y.val.property, he⟩,
      regular_mem_transversal s t d θ y hy⟩

#print axioms KingDimcaExperiment.exceptionalSet_semi
#print axioms KingDimcaExperiment.exceptionalSet_iff
#print axioms KingDimcaExperiment.exceptionalSet_closed
#print axioms KingDimcaExperiment.regular_fiber_singleton

open Metric
def exceptionalCarrier : Set (L) := {x : L | x.val.val ∈ B}
local notation "D" => exceptionalCarrier s t d θ

theorem exists_regular_coordinates :
    ∃ f : L → ℝ × (I → ℝ), Continuous f ∧
      (∀ x y, p x = p y → f x = f y) ∧
      (∀ x y, f x = f y ↔ x = y ∨ (x ∈ D ∧ y ∈ D)) := by
  have hw : ∃ w : L → ℝ, Continuous w ∧ ∀ x, w x = 0 ↔ x ∈ D := by
    by_cases hn : (D).Nonempty
    · exact ⟨fun x => infDist x (D), continuous_infDist_pt _, fun _ =>
        ((exceptionalSet_closed s t d θ).mem_iff_infDist_zero hn).symm⟩
    · refine ⟨fun _ => 1, continuous_const, fun x => ?_⟩
      exact iff_of_false one_ne_zero (fun h => hn ⟨x, h⟩)
  obtain ⟨w, hw, hz⟩ := hw
  let f : L → ℝ × (I → ℝ) := fun x => (w x, w x • x.val.val)
  have hf : Continuous f :=
    hw.prodMk (hw.smul (continuous_subtypeVal.comp continuous_subtypeVal))
  have he (x y : L) : f x = f y ↔ x = y ∨ (x ∈ D ∧ y ∈ D) := by
    constructor
    · intro h
      have h1 : w x = w y := congrArg Prod.fst h
      have h2 : w x • x.val.val = w y • y.val.val := congrArg Prod.snd h
      rw [← h1] at h2
      by_cases hx : w x = 0
      · exact Or.inr ⟨(hz x).mp hx, (hz y).mp (h1.symm.trans hx)⟩
      · exact Or.inl (Subtype.ext (Subtype.ext (smul_right_injective _ hx h2)))
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · simp [f, (hz x).mpr hx, (hz y).mpr hy]
  refine ⟨f, hf, ?_, he⟩
  intro x y h
  apply (he x y).mpr
  by_cases hx : x.val.val ∈ B
  · exact Or.inr ⟨hx, (exceptionalSet_iff s t d θ y).mpr
      (h ▸ (exceptionalSet_iff s t d θ x).mp hx)⟩
  · exact Or.inl (regular_fiber_singleton s t d θ x y hx h)

#print axioms KingDimcaExperiment.exists_regular_coordinates

/-- The coordinates descend to the actual orbit space, identifying precisely
the exceptional orbits with one another. -/
theorem quotient_regular_coordinates :
    ∃ g : space s t d θ → ℝ × (I → ℝ), Continuous g ∧
      ∀ x y, g x = g y ↔ x = y ∨ (x ∈ p '' (D) ∧ y ∈ p '' (D)) := by
  obtain ⟨f, hf, hi, he⟩ := exists_regular_coordinates s t d θ
  have hq := closureProjection_quotient s t d θ
  let g : space s t d θ → ℝ × (I → ℝ) := fun y => f (hq.surjective y).choose
  have hg (x : L) : g (p x) = f x := hi _ _ (hq.surjective (p x)).choose_spec
  refine ⟨g, hq.continuous_iff.mpr ?_, ?_⟩
  · rw [show g ∘ p = f from funext hg]
    exact hf
  · intro x y
    obtain ⟨a, rfl⟩ := hq.surjective x
    obtain ⟨b, rfl⟩ := hq.surjective y
    rw [hg, hg]
    constructor
    · intro h
      rcases (he a b).mp h with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    · rintro (h | ⟨⟨u, hu, hua⟩, ⟨v, hv, hvb⟩⟩)
      · exact hi _ _ h
      · exact (hi u a hua).symm.trans (((he u v).mpr (Or.inr ⟨hu, hv⟩)).trans (hi v b hvb))

end KingDimcaExperiment
#print axioms KingDimcaExperiment.quotient_regular_coordinates
