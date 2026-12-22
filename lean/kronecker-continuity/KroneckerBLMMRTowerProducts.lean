import KroneckerBLMMRTowerPatches
import KroneckerBLMMRTowerChart
import KroneckerBLMMRTowerArms
import KroneckerBLMMRTowerOpen
import KroneckerBLMMRFlagLineCompact

/-!
# Projective towers from fine covers on partial flag spaces

The only covering condition used for one step concerns its base.
Both the projective fibre and the local representatives on the next
space follow from the line parametrization.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

def Covers (m : ℕ) (R : Finset Label) : Prop :=
  ∀ K : Cut, (∃ t, (tail R K t).Nonempty) → FineCovers (Partial m R K)

theorem Covers.products {m : ℕ} {R : Finset Label} (h : Covers m R)
    (hr : R.Nonempty) : Products m R := by
  intro K t i hi hl
  let H := advance K t i.val.val.2
  let : T2Space (Partial m R H) := partial_t2 m hr H
  let : CompactSpace (lines (Fintype.card (Rest R K t))) := lines_compact _
  have hc := h K ⟨t,i.val,i.property⟩
  refine patch_products (X := Partial m R K) (Y := Partial m R H)
    (F := lines (Fintype.card (Rest R K t))) (forget m R (le_advance i)) (proj m R H)
    hc (continuous_forget m R (le_advance i)) ?_
  intro x
  obtain ⟨U,hu,hx,a,ha,hs⟩ := hl x
  refine ⟨U,hu,hx,?_⟩
  intro D _ hd
  let j : D → U := fun y => ⟨y.val,hd y.property⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  exact refinement_chart hr i hi D (a ∘ j) (ha.comp hj) (fun y => hs (j y))

theorem Covers.charts {m : ℕ} {R : Finset Label} (h : Covers m R) (hr : R.Nonempty) :
    FinalCharts m (size false R) (size true R) R :=
  final_charts hr (h.products hr)

end BLMMRPrimitive.Flags.Tower
end
