import KroneckerBLMMRFlagPatch
import KroneckerBLMMRFlagChartCover
import KroneckerBLMMREulerSwap
import KroneckerBLMMREulerWall

/-!
# Projective bundle charts from local sections of the factor spaces

The two bundles use independent covers and can have different ranks.
The Euler computation uses the same ordering of the base factors for
both directions, so we pull the second product back along the swap.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem projective_product (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (he : S ∪ T = R) (hs : LocalLifts (locus m w c S)) (hu : LocalLifts (locus m w c T))
    (hf : FineCovers (orbit (locus m w c S) × orbit (locus m w c T)))
    (D : locus m w c S) (E : locus m w c T) :
    LocalProduct (orbit (locus m w c S) × orbit (locus m w c T))
      (orbit (nonsplit m w c R T)) (lines (finrank ℂ (ExtensionSpace D.val E.val))) := by
  choose O ho hz hP using local_blocks hw hg ht hs hu D E
  obtain ⟨A,hA⟩ := hf O ho hz
  let := lines_compact (finrank ℂ (ExtensionSpace D.val E.val))
  let := nonsplit_t2 m hw hg ht he
  apply LocalProduct.of_compact_patches A (factorMap hw hg ht he)
  intro i
  obtain ⟨x,K,hk,hc,hsub⟩ := hA i
  obtain ⟨P,hp⟩ := (hP x).restrict hsub
  exact ⟨K,hk,hc,P.parametrize hw hg ht he hp⟩

def FactorCharts (U : Set (Blocks m S S)) (V : Set (Blocks m T T)) : Prop :=
  LocalLifts U ∧ LocalLifts V ∧ Nonempty (GoodAtlas (orbit U)) ∧
    FineCovers (orbit U × orbit V) ∧ FineCovers (orbit V × orbit U)

theorem FactorCharts.bundles (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (h : FactorCharts (locus m w c S) (locus m w c T))
    (hs : (locus m w c S).Nonempty) (hu : (locus m w c T).Nonempty)
    {N : Prop} (hn : N) :
    BundleCharts (locus m w c S) (locus m w c T)
      (nonsplit m w c (S ∪ T) T) (nonsplit m w c (S ∪ T) S) N := by
  obtain ⟨B,hB⟩ := hs
  obtain ⟨C,hC⟩ := hu
  obtain ⟨h₁,h₂,hA,h₃,h₄⟩ := h
  have hp := projective_product hw hg ht rfl h₁ h₂ h₃ ⟨B,hB⟩ ⟨C,hC⟩
  have hm := projective_product hw hg ht.flip (Finset.union_comm T S) h₂ h₁ h₄ ⟨C,hC⟩ ⟨B,hB⟩
  exact ⟨B,hB,C,hC,hA,hp,LocalProduct.changeBase (Homeomorph.prodComm _ _) hm,hn⟩

end BLMMRPrimitive.Flags
end
