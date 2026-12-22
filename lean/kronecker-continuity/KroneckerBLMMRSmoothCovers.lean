import KroneckerBLMMRSmoothSmall
import KroneckerBLMMRTowerEquations
import KroneckerBLMMRFlagStarCompact
import KroneckerBLMMRTowerGeometry

/-!
# Good covers for all wall factors and all partial flag cuts

The filtered orbit equations supply analytic coordinate changes. The
tower uses the subspace of endomorphisms preserving just the steps at
a cut. The compactness inputs enter only in the finite refinements.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace BLMMRPrimitive.Flags

variable {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem locus_coordinates (m : ℕ) (hw : Decreasing L w) (hr : R ∈ family L) (x : ℚ) :
    SmallCoordinates (orbit (locus m w x R)) := by
  obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw x (slope w x R)
  exact (filteredEquations (θ := θ) (mem_family.mp hr).2 (isOpen_locus m hw hr x)
    (saturated_locus m w x R) (fun A hA => (hθ R hr rfl A).mpr hA)).small

theorem factor_covers (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (hr : rate T < rate S) :
    FineCovers (orbit (locus m w c S)) ∧ FineCovers (orbit (locus m w c T)) := by
  obtain ⟨cs,ct,_⟩ := wall_compact m hw hg ht hr
  let := cs
  let := ct
  let := locus_t2 m hw ht.1 c
  let := locus_t2 m hw ht.2.1 c
  exact ⟨(locus_coordinates m hw ht.1 c).fine,(locus_coordinates m hw ht.2.1 c).fine⟩

theorem Tower.partial_coordinates (m : ℕ) (K : Tower.Cut) (hr : R.Nonempty)
    (hc : (size false R).Coprime (size true R)) :
    SmallCoordinates (Tower.Partial m R K) :=
  (Tower.partialEquations m K hr hc).small

theorem Tower.partial_covers (m : ℕ) (K : Tower.Cut) (hr : R.Nonempty)
    (hc : (size false R).Coprime (size true R)) :
    FineCovers (Tower.Partial m R K) := by
  let := Tower.partial_t2 m hr K
  let := (Tower.partial_ready m hr hc.symm K).1
  exact (Tower.partial_coordinates m K hr hc).fine

end BLMMRPrimitive.Flags
end
