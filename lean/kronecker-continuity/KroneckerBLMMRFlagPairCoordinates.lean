import KroneckerBLMMREulerCoordinates
import KroneckerBLMMREulerVacant
import KroneckerBLMMRFlagAdaptedCover
import KroneckerBLMMRFlagOrbitPieces
import KroneckerBLMMRFlagWallHausdorff

/-!
# Local coordinates for a chamber with a closed stratum

The chart coordinates of the changed locus are a coordinate subspace.
The chart domains are open and may miss this subspace. Compactness
converts simultaneous local convexity into a finite cover of the pair.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

def SmallCoordinates (X : Type) [TopologicalSpace X] : Prop :=
  ∃ C : Coordinates X, C.Small

theorem SmallCoordinates.fine {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (h : SmallCoordinates X) : FineCovers X := by
  obtain ⟨C,hC⟩ := h
  exact hC.fine

variable {m : ℕ} {R : Finset Label} {X D : Set (Blocks m R R)}

def AxisCoordinates (X D : Set (Blocks m R R)) : Prop :=
  ∃ C : Coordinates (orbit X), C.Small ∧
    ∀ i p, C.chart i p ∈ Set.range (orbitInclusion ((fun _ h => h.1) : X \ D ⊆ X)) ↔
      p.val.2 = 0

theorem AxisCoordinates.cover [T2Space (orbit X)] [CompactSpace (orbit X)]
    (hd : D ⊆ X) (hs : Saturated D) (hx : Saturated X) (ho : IsOpen D)
    (h : AxisCoordinates X D) : PairCover X D := by
  obtain ⟨C,hC,hz⟩ := h
  have hv := open_orbitInclusion hd hs (ho.preimage continuous_subtypeVal)
  have he : ((Subtype.val : X → Blocks m R R) ⁻¹' (X \ D)) =
      ((Subtype.val : X → Blocks m R R) ⁻¹' D)ᶜ := by
    ext x
    exact and_iff_right x.property
  have ha := closed_orbitInclusion ((fun _ h => h.1) : X \ D ⊆ X) (hx.sdiff hs)
    (by rw [he]; exact (ho.preimage continuous_subtypeVal).isClosed_compl)
  obtain ⟨k,U,hu,hcov,_,hi⟩ := hC.refine (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ => Set.mem_univ _)
  refine ⟨hd,k,U,hu,hcov,?_⟩
  intro s hsn
  by_cases hn : (⋂ j ∈ s, U j : Set (orbit X)).Nonempty
  · obtain ⟨i,hsu,hconv⟩ := hi s hsn hn
    have hop : IsOpen (⋂ j ∈ s, U j : Set (orbit X)) := by
      rw [show (⋂ j ∈ s, U j : Set (orbit X)) = ⋂ j : s, U j.val by
        ext x
        exact ⟨fun h => Set.mem_iInter.mpr fun j => Set.mem_iInter₂.mp h j.val j.property,
          fun h => Set.mem_iInter₂.mpr fun j hj => Set.mem_iInter.mp h ⟨j,hj⟩⟩]
      exact isOpen_iInter_of_finite fun j => hu j.val
    exact axis_chart_on (C.opened i) (C.chart i) (C.embedding i) ha.isEmbedding
      hv.isEmbedding (orbit_range_compl hd hs hx) (hz i) hop hsu hconv
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact ConvexPatch.empty _ _

end BLMMRPrimitive.Flags
end
