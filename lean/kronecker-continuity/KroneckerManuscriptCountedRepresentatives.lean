import KroneckerManuscriptFixedCoverCount
import KroneckerBetaBaselineCorrespondence

/-!
Proposition 7.67 (`prop:cover-count`, p. 151) for every family of representatives.
The support classes are colored support quivers with vertex dimensions, before
embedding into a universal cover. The implementation parameter is n = k - 2.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerManuscriptCountedRepresentatives
open KroneckerManuscriptFixedCoverCount KroneckerFiniteChainInputs
open KroneckerChainLocalSlotClasses KroneckerChainSlotAssignments
open KroneckerDimensionedChainGluing KroneckerDimensionedSupportClasses
open KroneckerChainRepresentativeIndependence KroneckerManuscriptSlotBounds
open KroneckerManuscriptSupportBound
attribute [local instance] Classical.decEq Classical.propDecidable

variable {n a : ℕ} {x : ℝ} (hx : 100000 ≤ x) (ha : ((n : ℝ) + 2) * x = a)

/-- Definition 7.64(2). A choice of block representatives for each marked chain. -/
abbrev Representatives := ∀ X : Marked hx ha,
  RepresentativeFamily (dimensions (input hx ha X).1) (input hx ha X).2.1

/-- Definition 7.64(2). The condition that the selected family represents each marked chain. -/
def Represents (ρ : Representatives hx ha) : Prop :=
  ∀ X, representedClass (ρ X) = (input hx ha X).2.2

/-- Definition 7.64(3). The dimensioned support class attached to a marked chain and a chosen
family of representatives. -/
def supportClass (ρ : Representatives hx ha) (X : Marked hx ha) :
    Quotient dimensionedSetoid :=
  Quotient.mk dimensionedSetoid (gluedRepresentative (ρ X))

/-- Definition 7.64(3). The finite set of dimensioned support classes for the chosen family of
representatives. -/
def supportClasses (ρ : Representatives hx ha) : Finset (Quotient dimensionedSetoid) :=
  Finset.univ.image (supportClass hx ha ρ)

theorem supportClass_eq (ρ : Representatives hx ha) (hρ : Represents hx ha ρ)
    (X : Marked hx ha) : supportClass hx ha ρ X = forgetInput (input hx ha X) := by
  change Quotient.mk dimensionedSetoid (gluedRepresentative (ρ X)) =
    dimensionedGlueClasses (input hx ha X).2.2
  rw [← dimensioned_glue_of_representative (ρ X), hρ X]

/-- Definition 7.64. The parameters hx and ha fix a and k = n + 2.
The codomain consists of the classes attained for this family ρ. -/
def SuppClassMap (ρ : Representatives hx ha) (X : Marked hx ha) :
    {q // q ∈ supportClasses hx ha ρ} :=
  ⟨supportClass hx ha ρ X, Finset.mem_image.mpr ⟨X, Finset.mem_univ X, rfl⟩⟩

/-- Lemma 7.65. Compare the two maps in the common ambient quotient. -/
theorem SuppClassMap_independent (ρ ρ' : Representatives hx ha)
    (hρ : Represents hx ha ρ) (hρ' : Represents hx ha ρ') :
    (fun X => (SuppClassMap hx ha ρ X).val) =
      (fun X => (SuppClassMap hx ha ρ' X).val) := by
  funext X
  exact (supportClass_eq hx ha ρ hρ X).trans (supportClass_eq hx ha ρ' hρ' X).symm

theorem supportClasses_eq (ρ : Representatives hx ha) (hρ : Represents hx ha ρ) :
    supportClasses hx ha ρ = (inputs hx ha).image forgetInput := by
  unfold supportClasses inputs
  rw [Finset.image_image]
  congr 1
  funext X
  exact supportClass_eq hx ha ρ hρ X

theorem supportClasses_independent (ρ ρ' : Representatives hx ha)
    (hρ : Represents hx ha ρ) (hρ' : Represents hx ha ρ') :
    supportClasses hx ha ρ = supportClasses hx ha ρ' :=
  (supportClasses_eq hx ha ρ hρ).trans (supportClasses_eq hx ha ρ' hρ').symm

/-- Proposition 7.67 (`prop:cover-count`, p. 151), including the arbitrary representative family. -/
theorem cover_count (ρ : Representatives hx ha) (hρ : Represents hx ha ρ)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (H : SlotBounds256 A B) :
    manuscriptLower n a x A B ≤ ((supportClasses hx ha ρ).card : ℝ) := by
  rw [supportClasses_eq hx ha ρ hρ]
  exact support_lower hx ha A B hA hB H

theorem ratio_ge (a k : ℕ) (hk : 2 ≤ k) (ha : 100000 * k ≤ a) :
    (100000 : ℝ) ≤ (a : ℝ) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  apply (le_div_iff₀ hkR).mpr
  exact_mod_cast ha

theorem ratio_eq (a k : ℕ) (hk : 2 ≤ k) :
    (((k - 2 : ℕ) : ℝ) + 2) * ((a : ℝ) / k) = a := by
  have hkR : (((k - 2 : ℕ) : ℝ) + 2) = k := by
    exact_mod_cast Nat.sub_add_cancel hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [hkR]
  field_simp

/-- Proposition 7.67 (`prop:cover-count`, p. 151) in the manuscript parameters a and k, with its displayed
constant and every family of representatives of the marked chains. -/
theorem cover_count_manuscript (a k : ℕ) (hk : 2 ≤ k) (ha : 100000 * k ≤ a)
    (ρ : Representatives (ratio_ge a k hk ha) (ratio_eq a k hk))
    (hρ : Represents (ratio_ge a k hk ha) (ratio_eq a k hk) ρ)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (H : SlotBounds256 A B) :
    (256 / 27 : ℝ)^a * ((a : ℝ) / k)^(-5 / 2 : ℝ) *
        (A^2 / (8 * B * (1 / 100 : ℝ) * (256 : ℝ)^2)) *
        ((6 * A * B * (1 / 100 : ℝ) * (1 - 256 / ((a : ℝ) / k))^2) /
          (256 / 27 : ℝ))^(k - 1) ≤
      ((supportClasses (ratio_ge a k hk ha) (ratio_eq a k hk) ρ).card : ℝ) := by
  have hpow : k - 2 + 1 = k - 1 := by omega
  simpa only [manuscriptLower, KroneckerLatticeScaleNormalization.gamma, hpow] using
    cover_count (ratio_ge a k hk ha) (ratio_eq a k hk) ρ hρ A B hA hB H

end KroneckerManuscriptCountedRepresentatives
