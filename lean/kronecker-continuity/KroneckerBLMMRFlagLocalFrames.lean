import KroneckerBLMMRFlagFrameOpen
import KroneckerBLMMRFlagLineLift
import KroneckerBLMMRFlagEvaluation
import KroneckerBLMMRFlagTimes

/-!
# Local choices of coordinates on the quotient of arrow blocks

At stable factors the coboundary is injective and the dimension of
the quotient is constant. Lifts of a basis at one pair therefore give
coordinates for all pairs in an open neighbourhood.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {L S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)

include hw hg ht

theorem tied_coboundary_injective (B : locus m w c S) (C : locus m w c T) :
    Function.Injective (coboundary B.val C.val) := by
  obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw c (slope w c S)
  have hb := (hθ S ht.1 rfl B.val).mpr B.property
  have hc := (hθ T ht.2.1 ht.2.2.2.symm C.val).mpr C.property
  exact stable_coboundary_injective hb hc (rate_distinct_sizes (hg.transverse ht))

theorem tied_rank_eq (B D : locus m w c S) (C E : locus m w c T) :
    finrank ℂ (ExtensionSpace B.val C.val) = finrank ℂ (ExtensionSpace D.val E.val) := by
  have h₁ := extension_dim_of_injective B.val C.val 0 0 (tied_coboundary_injective hw hg ht B C)
  have h₂ := extension_dim_of_injective D.val E.val 0 0 (tied_coboundary_injective hw hg ht D E)
  exact_mod_cast h₁.trans h₂.symm

theorem local_frame (D : locus m w c S) (E : locus m w c T)
    (B : locus m w c S) (C : locus m w c T) :
    ∃ f : (Fin (finrank ℂ (ExtensionSpace D.val E.val)) → ℂ) →ₗ[ℂ] Blocks m S T,
      ∃ O : Set (Blocks m S S × Blocks m T T), IsOpen O ∧ (B.val,C.val) ∈ O ∧
        ∀ p ∈ O, Function.Bijective ((extensionClass p.1 p.2).comp f) := by
  rw [← tied_rank_eq hw hg ht B D C E]
  obtain ⟨f,hf⟩ := line_lift B.val C.val
  refine ⟨f,_,isOpen_combined f,?_,?_⟩
  · exact (combined_bijective_iff B.val C.val f).mpr
      ⟨tied_coboundary_injective hw hg ht B C,hf⟩
  · intro p hp
    exact ((combined_bijective_iff p.1 p.2 f).mp hp).2

end BLMMRPrimitive.Flags
end
