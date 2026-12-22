import KroneckerBLMMRFlagChartCover
import KroneckerBLMMREulerSwap

/-!
# Transporting fine covers along a homeomorphism

Transfer the prescribed neighbourhoods to the original space. Pull
back its good atlas and take the images of the compact enlargements
under the inverse homeomorphism.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem FineCovers.changeBase {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) (h : FineCovers X) : FineCovers Y := by
  intro O ho hx
  let W (x : X) := e.symm ⁻¹' O (e.symm x)
  have hw (x : X) : IsOpen (W x) := (ho (e.symm x)).preimage e.symm.continuous
  obtain ⟨A,hA⟩ := h W hw (fun x => hx (e.symm x))
  refine ⟨A.pullback e,?_⟩
  intro i
  obtain ⟨x,K,hk,hc,hs⟩ := hA i
  refine ⟨e.symm x,e.symm '' K,?_,hc.image e.symm.continuous,?_⟩
  · intro y hy
    exact ⟨e y,hk hy,e.symm_apply_apply y⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hs hy

end BLMMRPrimitive.Flags
end
