import KroneckerBLMMRFlagBlockFamily
import KroneckerBLMMRFlagBaseLifts
import KroneckerBLMMRFlagLocalFrames

/-!
# Local coordinates on the extension spaces from local representatives

A neighbourhood in the base gives representatives in each factor.
Restrict to the open set where the lifts of a fixed basis give a
complement to the image of the coboundary.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags
open Module

/-- A finite good cover subordinate to any neighbourhood cover, with
compact enlargements inside the prescribed neighbourhoods. -/
def FineCovers (X : Type) [TopologicalSpace X] : Prop :=
  ∀ O : X → Set X, (∀ x, IsOpen (O x)) → (∀ x, x ∈ O x) →
    ∃ A : GoodAtlas X, ∀ i, ∃ (x : X) (K : Set X),
      A.patch i ⊆ K ∧ IsCompact K ∧ K ⊆ O x

variable {m n : ℕ} {L S T : Finset Label} {w : Label → ℚ} {c : ℚ}

def HasBlocks (m : ℕ) (w : Label → ℚ) (c : ℚ) (S T : Finset Label) (n : ℕ)
    (K : Set (orbit (locus m w c S) × orbit (locus m w c T))) : Prop :=
  ∃ P : BlockFamily m w c S T n K, ∀ x, P.base x = x.val

theorem HasBlocks.restrict {K O : Set (orbit (locus m w c S) × orbit (locus m w c T))}
    (h : HasBlocks m w c S T n O) (hk : K ⊆ O) : HasBlocks m w c S T n K := by
  obtain ⟨P,hP⟩ := h
  let g : K → O := fun x => ⟨x.val,hk x.property⟩
  have hg : Continuous g := continuous_subtypeVal.subtype_mk _
  exact ⟨⟨P.left ∘ g,P.right ∘ g,P.contLeft.comp hg,P.contRight.comp hg,
    P.lift,fun y => P.bijective (g y)⟩,fun y => hP (g y)⟩

theorem local_blocks (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (hs : LocalLifts (locus m w c S)) (hu : LocalLifts (locus m w c T))
    (D : locus m w c S) (E : locus m w c T)
    (z : orbit (locus m w c S) × orbit (locus m w c T)) :
    ∃ O : Set (orbit (locus m w c S) × orbit (locus m w c T)), IsOpen O ∧ z ∈ O ∧
      HasBlocks m w c S T (finrank ℂ (ExtensionSpace D.val E.val)) O := by
  obtain ⟨W,ho,hz,a,b,ha,hb,hq⟩ := hs.pair hu z
  let x : W := ⟨z,hz⟩
  obtain ⟨f,N,hn,hx,hf⟩ := local_frame hw hg ht D E (a x) (b x)
  let g : W → Blocks m S S × Blocks m T T := fun y => ((a y).val,(b y).val)
  have hg' : Continuous g := ha.subtypeVal.prodMk hb.subtypeVal
  let O := (Subtype.val : W → _) '' (g ⁻¹' N)
  have hop : IsOpen O := ho.isOpenMap_subtypeVal _ (hn.preimage hg')
  have hw' (y : O) : y.val ∈ W := by
    obtain ⟨u,_,he⟩ := y.property
    exact he ▸ u.property
  let i : O → W := fun y => ⟨y.val,hw' y⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hmem (y : O) : g (i y) ∈ N := by
    obtain ⟨u,hu',he⟩ := y.property
    rw [show i y = u from Subtype.ext he.symm]
    exact hu'
  exact ⟨O,hop,⟨x,hx,rfl⟩,⟨a ∘ i,b ∘ i,ha.comp hi,hb.comp hi,f,
    fun y => hf (g (i y)) (hmem y)⟩,fun y => hq (i y)⟩

end BLMMRPrimitive.Flags
end
