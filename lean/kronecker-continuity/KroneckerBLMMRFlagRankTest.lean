import KroneckerBLMMRFlagLocalFrames
import KroneckerBLMMRFlagPresentation

/-!
# Testing which directions of a wall can contribute

For nonempty factors the strict comparison of two finite counts
decides nonemptiness of the nonsplit locus. No Euler number occurs in
this test.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

def PositiveRank (m : ℕ) (S T : Finset Label) : Prop :=
  (allowed S T).card < m * size true S * size false T

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem rank_test (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (B : locus m w c S) (C : locus m w c T) :
    Nontrivial (ExtensionSpace B.val C.val) ↔ PositiveRank m S T := by
  have h := extension_dim_of_injective B.val C.val 0 0 (tied_coboundary_injective hw hg ht B C)
  rw [form_eq_card, ← Nat.cast_mul, ← Nat.cast_mul] at h
  rw [← Module.finrank_pos_iff (R := ℂ)]
  unfold PositiveRank
  omega

theorem nonsplit_rank_test (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (he : S ∪ T = R) :
    (nonsplit m w c R T).Nonempty ↔
      (locus m w c S).Nonempty ∧ (locus m w c T).Nonempty ∧ PositiveRank m S T := by
  rw [nonsplit_nonempty_iff ht he]
  constructor
  · rintro ⟨B,hb,C,hc,h⟩
    exact ⟨⟨B,hb⟩,⟨C,hc⟩,(rank_test hw hg ht ⟨B,hb⟩ ⟨C,hc⟩).mp h⟩
  · rintro ⟨⟨B,hb⟩,⟨C,hc⟩,h⟩
    exact ⟨B,hb,C,hc,(rank_test hw hg ht ⟨B,hb⟩ ⟨C,hc⟩).mpr h⟩

end BLMMRPrimitive.Flags
