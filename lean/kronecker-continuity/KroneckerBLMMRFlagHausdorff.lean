import KroneckerBLMMRFlagClosedKernel
import KroneckerBLMMRFlagStableIso
import KroneckerBLMMRFlagOrbitOpen
import KroneckerBLMMRFlagEvaluation

/-!
# Hausdorff separation on filtered stable orbit spaces

For a common stability parameter the preimage of the quotient diagonal
is the locus where the coboundary has a nonzero kernel. This locus is
closed, and the orbit projection is open on every saturated subset.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags
open Topology

theorem isOpenQuotientMap_orbit {m : ℕ} {R : Finset Label} {U : Set (Blocks m R R)}
    (hs : Saturated U) : IsOpenQuotientMap (Quotient.mk (orbitRel U)) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_orbit hs⟩

theorem orbit_t2 {m : ℕ} {R : Finset Label} {θ : Parameter} {U : Set (Blocks m R R)}
    (hr : R.Nonempty) (hs : Saturated U) (h : ∀ A ∈ U, θ.Stable A) :
    T2Space (orbit U) := by
  change T2Space (Quotient (orbitRel U))
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_orbit hs)).mpr
  let F : U × U → Blocks m R R × Blocks m R R := fun p => (p.1.val, p.2.val)
  have hc : Continuous F := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)
  have he : {p : U × U | Quotient.mk (orbitRel U) p.1 = Quotient.mk (orbitRel U) p.2} =
      F ⁻¹' {p : Blocks m R R × Blocks m R R |
        ∃ f : Changes R R, f ≠ 0 ∧ coboundary p.1 p.2 f = 0} := by
    ext p
    change Quotient.mk (orbitRel U) p.1 = Quotient.mk (orbitRel U) p.2 ↔
      ∃ f : Changes R R, f ≠ 0 ∧ coboundary p.1.val p.2.val f = 0
    have hk := stable_iso_iff_kernel hr (h p.1.val p.1.property) (h p.2.val p.2.property)
    exact ⟨fun e => hk.mp (Quotient.exact e), fun hz => Quotient.sound (hk.mpr hz)⟩
  rw [he]
  exact (closed_nonzero_kernel m R).preimage hc

theorem saturated_locus (m : ℕ) (w : Label → ℚ) (c : ℚ) (R : Finset Label) :
    Saturated (locus m w c R) := by
  intro A B hi
  exact (slopeStable_iso hi w c).mp

theorem locus_t2 {L R : Finset Label} {w : Label → ℚ} (m : ℕ)
    (hw : Decreasing L w) (hr : R ∈ family L) (c : ℚ) :
    T2Space (orbit (locus m w c R)) := by
  obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw c (slope w c R)
  apply orbit_t2 (θ := θ) (mem_family.mp hr).2 (saturated_locus m w c R)
  intro A ha
  exact (hθ R hr rfl A).mpr ha

end BLMMRPrimitive.Flags
