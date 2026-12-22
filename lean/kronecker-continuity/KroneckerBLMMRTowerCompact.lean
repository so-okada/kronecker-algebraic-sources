import KroneckerBLMMRTowerCompactPatch
import KroneckerBLMMRTowerChart
import KroneckerBLMMRTowerOpen
import KroneckerBLMMRTowerCanonical
import KroneckerBLMMRFlagLineCompact

/-!
# Projective bundles without a good-cover assumption

Each line chart over a compact neighbourhood of the base is a
homeomorphism. Compactness and local sections therefore propagate
from the canonical stable orbit space along the tower.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower
open KroneckerAllMPublishedDatum

variable {m : ℕ} {R : Finset Label} {K : Cut} {t : Bool}

def Ready (m : ℕ) (R : Finset Label) (K : Cut) : Prop :=
  CompactSpace (Partial m R K) ∧ Lifts m R K

theorem ready_zero (m : ℕ) (hr : R.Nonempty) (hc : (size true R).Coprime (size false R)) :
    Ready m R 0 := by
  obtain ⟨e⟩ := start_homeomorph m R
  let := KingWalterExperiment.canonical_compact (datum m (size true R) (size false R))
    (acyclic _ _ _) (balanced _ _ _) (indivisible _ _ _ hc)
  exact ⟨e.surjective.compactSpace e.continuous,start_lifts m R hr⟩

def Bundle (m : ℕ) (i : Rest R K t) : Prop :=
  let f := forget m R (le_advance i)
  Continuous f ∧ ∀ x : Partial m R K, ∃ U : Set (Partial m R K), IsOpen U ∧ x ∈ U ∧
    ∃ e : (f ⁻¹' U : Set (Partial m R (advance K t i.val.val.2))) ≃ₜ
      (U × lines (Fintype.card (Rest R K t))), ∀ y, (e y).1.val = f y.val

theorem Ready.step (h : Ready m R K) (hr : R.Nonempty) (i : Rest R K t) (hi : First i) :
    Ready m R (advance K t i.val.val.2) ∧ Bundle m i := by
  let H := advance K t i.val.val.2
  let := h.1
  let := partial_t2 m hr K
  let := partial_t2 m hr H
  let := lines_compact (Fintype.card (Rest R K t))
  have hf := continuous_forget m R (le_advance i)
  have step := compact_products (X := Partial m R K) (Y := Partial m R H)
    (F := lines (Fintype.card (Rest R K t))) (forget m R (le_advance i)) (proj m R H) hf
  suffices hs : ∀ x : Partial m R K, ∃ U : Set (Partial m R K), IsOpen U ∧ x ∈ U ∧
      ∀ D : Set (Partial m R K), IsCompact D → D ⊆ U →
        ∃ g : D × lines (Fintype.card (Rest R K t)) → Partial m R H,
          Continuous g ∧ Function.Injective g ∧ (∀ z, forget m R (le_advance i) (g z) = z.1.val) ∧
          (∀ y, forget m R (le_advance i) y ∈ D → ∃ z, g z = y) ∧
          ∀ z, ∃ O : Set (D × lines (Fintype.card (Rest R K t))), IsOpen O ∧ z ∈ O ∧
            ∃ r : O → Rep m R, Continuous r ∧ ∀ u, proj m R H (r u) = g u.val by
    obtain ⟨hc,hb,hl⟩ := step hs
    exact ⟨⟨hc,hl⟩,hf,hb⟩
  intro x
  obtain ⟨U,hu,hx,a,ha,hs⟩ := h.2 x
  refine ⟨U,hu,hx,?_⟩
  intro D _ hd
  let j : D → U := fun y => ⟨y.val,hd y.property⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  exact refinement_chart hr i hi D (a ∘ j) (ha.comp hj) (fun y => hs (j y))

end BLMMRPrimitive.Flags.Tower
end
