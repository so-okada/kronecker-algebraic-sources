import RealDefinableBasis
import QuotientModelTopology

/-!
Definable identification implies ordinary openness when saturations of open
sets are open. Definability uses mathlib's real-ring formulas; the graph and
relative subsets are encoded explicitly in ambient coordinate spaces.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set Topology TopologicalSpace
open scoped KingDimcaExperiment

variable {α β : Type} {X : Set (α → ℝ)} {Y : Set (β → ℝ)}

def realDefinableIn (X : Set (α → ℝ)) (U : Set X) : Prop :=
  (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (Subtype.val '' U)

/-- Target coordinates precede source coordinates, so projection quantifies the source. -/
def realMapGraph (q : X → Y) : Set ((β ⊕ α) → ℝ) :=
  {z | ∃ x : X, x.val = z ∘ Sum.inr ∧ (q x).val = z ∘ Sum.inl}

theorem realDefinableIn_preimage
    (hX : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring X)
    {U : Set (α → ℝ)} (hU : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring U) :
    realDefinableIn X (Subtype.val ⁻¹' U) := by
  have heq : Subtype.val '' (Subtype.val ⁻¹' U : Set X) = X ∩ U := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, hu⟩
    · rintro ⟨hx, hu⟩
      exact ⟨⟨x, hx⟩, hu, rfl⟩
  change (Set.univ : Set ℝ).Definable FirstOrder.Language.ring _
  rw [heq]
  exact hX.inter hU

theorem realDefinableIn_compl
    (hY : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring Y)
    {U : Set Y} (hU : realDefinableIn Y U) : realDefinableIn Y Uᶜ := by
  have heq : Subtype.val '' Uᶜ = Y \ (Subtype.val '' U) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.property, ?_⟩
      rintro ⟨v, hv, h⟩
      exact hu (Subtype.ext h ▸ hv)
    · rintro ⟨hy, hu⟩
      exact ⟨⟨y, hy⟩, fun h => hu ⟨⟨y, hy⟩, h, rfl⟩, rfl⟩
  change (Set.univ : Set ℝ).Definable FirstOrder.Language.ring _
  rw [heq]
  exact hY.sdiff hU

/-- Images of definable relative subsets are actual existential projections of the graph. -/
theorem realDefinableIn_image [Finite α] (q : X → Y)
    (hq : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (realMapGraph q))
    {U : Set X} (hU : realDefinableIn X U) : realDefinableIn Y (q '' U) := by
  have h := (hq.inter (hU.preimage_comp Sum.inr)).exists_of_finite
  have heq : Subtype.val '' (q '' U) =
      {y : β → ℝ | ∃ u : α → ℝ,
        Sum.elim y u ∈ realMapGraph q ∩
          (fun z => z ∘ Sum.inr) ⁻¹' (Subtype.val '' U)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.val, ⟨x, rfl, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rintro ⟨u, ⟨x, hxu, hqy⟩, ⟨x', hx', hx'u⟩⟩
      change x.val = u at hxu
      change (q x).val = y at hqy
      change x'.val = u at hx'u
      have hxx : x' = x := Subtype.ext (hx'u.trans hxu.symm)
      exact ⟨q x, ⟨x, hxx ▸ hx', rfl⟩, hqy⟩
  change (Set.univ : Set ℝ).Definable FirstOrder.Language.ring _
  rw [heq]
  exact h

/-- Only definable closed-set tests are needed; arbitrary ordinary opens are then covered by
explicit definable basis sets. The saturation hypothesis is supplied by an open orbit projection. -/
theorem isOpenMap_of_realDefinableIdentification [Finite α] (q : X → Y)
    (hX : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring X)
    (hY : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring Y)
    (hq : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (realMapGraph q))
    (hidentify : ∀ C : Set Y, realDefinableIn Y C → IsClosed (q ⁻¹' C) → IsClosed C)
    (hsaturate : ∀ U : Set X, IsOpen U → IsOpen (q ⁻¹' (q '' U))) : IsOpenMap q := by
  let B : Set (Set X) := Set.preimage Subtype.val '' realCoordinateBasis α
  have hB : IsTopologicalBasis B :=
    isTopologicalBasis_subtype isTopologicalBasis_realCoordinateBasis (fun x => x ∈ X)
  apply isOpenMap_of_basis_identification q B hB {C | realDefinableIn Y C}
  · intro U hU
    obtain ⟨W, hW, rfl⟩ := hU
    exact realDefinableIn_compl hY
      (realDefinableIn_image q hq (realDefinableIn_preimage hX (realCoordinateBasis_definable hW)))
  · exact hidentify
  · intro U hU
    exact hsaturate U (hB.isOpen hU)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.realDefinableIn_image
#print axioms KingDimcaExperiment.isOpenMap_of_realDefinableIdentification
