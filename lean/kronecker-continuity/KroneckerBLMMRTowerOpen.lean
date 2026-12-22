import KroneckerBLMMRTowerOrbit
import KroneckerBLMMRTowerCentral
import KroneckerBLMMRTowerClosed
import KroneckerBLMMRFlagHausdorff

/-!
# Open projections and Hausdorff partial flag quotients

A change of basis preserving the prescribed steps sends each central
stable tuple into its own orbit. The inverse images of an open set
under these continuous maps cover its saturation. Openness of the
projection then transfers closedness of the relation to the diagonal.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower
open Topology

theorem proj_open (m : ℕ) (R : Finset Label) (K : Cut) :
    IsOpenMap (proj m R K) := by
  intro V hv
  have hq : IsQuotientMap (proj m R K) := isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro A ha
  obtain ⟨B, hb, he⟩ := ha
  obtain ⟨g, hg, hi⟩ := (proj_eq (K := K) A B).mp he.symm
  let F : Rep m R → Rep m R := fun X =>
    ⟨changeCoordinates g X.val, central_change g X⟩
  have hc : Continuous F :=
    ((continuous_changeCoordinates g m).comp continuous_subtypeVal).subtype_mk _
  have hAB : F A = B := Subtype.ext (changeCoordinates_eq g hi)
  refine ⟨F ⁻¹' V, ?_, hv.preimage hc, ?_⟩
  · intro X hx
    refine ⟨F X, hx, ?_⟩
    symm
    refine (proj_eq (K := K) X (F X)).mpr ⟨g, hg, ?_⟩
    intro j x
    change g false (arrowMap X.val j x) = arrowMap (changeCoordinates g X.val) j (g true x)
    rw [arrowMap_changeCoordinates, LinearEquiv.symm_apply_apply]
  · change F A ∈ V
    rw [hAB]
    exact hb

theorem isOpenQuotientMap_proj (m : ℕ) (R : Finset Label) (K : Cut) :
    IsOpenQuotientMap (proj m R K) :=
  ⟨proj_surjective m R K, continuous_proj m R K, proj_open m R K⟩

theorem partial_t2 (m : ℕ) {R : Finset Label} (hr : R.Nonempty) (K : Cut) :
    T2Space (Partial m R K) := by
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_proj m R K)).mpr
  have he : {p : Rep m R × Rep m R | proj m R K p.1 = proj m R K p.2} =
      {p : Rep m R × Rep m R | Related K p.1 p.2} := by
    ext p
    exact proj_eq (K := K) p.1 p.2
  rw [he]
  exact related_closed hr K

end BLMMRPrimitive.Flags.Tower
end
