import RealDefinableIdentification
import RealStableOrbitDefinability
import Mathlib.Topology.Homeomorph.Lemmas

/-!
A definable, continuous, surjective orbit-classifying map satisfying definable
identification has exactly the production quotient topology. Every use of
real coordinates is linked to the actual stable-family subtype.
Existence of such a map is not asserted.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerCanonicalStableOrbit
open scoped KingDimcaExperiment

variable {V A : Type} (s t : A → V) (d : V → ℕ) [Fintype V]

/-- Restrict the checked real coordinate homeomorphism to the exact stable locus. -/
def stableRealHomeomorph (θ : V → ℤ) : realStableLocus s t d θ ≃ₜ StableFamily s t d θ :=
  (representationRealHomeomorph s t d).subtype (fun _ => Iff.rfl)

variable [Fintype A] {β : Type} {Y : Set (β → ℝ)}

/-- The ordinary openness conclusion is derived from actual first-order definability tests. -/
theorem isOpen_orbitMap_of_realDefinableIdentification (θ : V → ℤ)
    (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (hY : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring Y)
    (hq : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
      (realMapGraph (q ∘ stableRealHomeomorph s t d θ)))
    (hidentify : ∀ C : Set Y, realDefinableIn Y C → IsClosed (q ⁻¹' C) → IsClosed C) :
    IsOpenMap q := by
  let e := stableRealHomeomorph s t d θ
  have hopen : IsOpenMap (q ∘ e) := by
    apply isOpenMap_of_realDefinableIdentification (q ∘ e)
      (realStableLocus_definable s t d θ) hY hq
    · intro C hC hpre
      exact hidentify C hC (e.isClosed_preimage.mp hpre)
    · intro U hU
      rw [Set.image_comp, Set.preimage_comp]
      have hsat : IsOpen (q ⁻¹' (q '' (e '' U))) := by
        rw [model_saturation s t d θ q hfibers]
        exact ((isOpen_project s t d θ) (e '' U) (e.isOpenMap U hU)).preimage
          (project_continuous s t d θ)
      exact hsat.preimage e.continuous
  exact e.isOpenQuotientMap.isOpenMap_iff.mpr hopen

/-- This conditional homeomorphism closes the ordinary-topology comparison.
The definable quotient map and its identification property are explicit inputs. -/
def orbitModelHomeomorphOfRealDefinableIdentification (θ : V → ℤ)
    (q : StableFamily s t d θ → Y)
    (hfibers : ∀ M N, q M = q N ↔ orbitRel s t d θ M N)
    (hcont : Continuous q) (hsurj : Function.Surjective q)
    (hY : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring Y)
    (hq : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
      (realMapGraph (q ∘ stableRealHomeomorph s t d θ)))
    (hidentify : ∀ C : Set Y, realDefinableIn Y C → IsClosed (q ⁻¹' C) → IsClosed C) :
    space s t d θ ≃ₜ Y :=
  orbitModelHomeomorph s t d θ q hfibers hcont hsurj
    (isOpen_orbitMap_of_realDefinableIdentification s t d θ q hfibers hY hq hidentify)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.stableRealHomeomorph
#print axioms KingDimcaExperiment.isOpen_orbitMap_of_realDefinableIdentification
#print axioms KingDimcaExperiment.orbitModelHomeomorphOfRealDefinableIdentification
