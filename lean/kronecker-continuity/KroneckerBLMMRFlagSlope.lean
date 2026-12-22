import KroneckerBLMMRFlagStability
import KroneckerCoprimeKingNumerator

/-!
# No proper tie at the coprime endpoint

The true arm is the source and the false arm is the sink.
The argument applies to every pair of subspaces, independently of
the arrows or the choice of flag weights.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

def slopeNumerator {S : Finset Label} (a b : ℕ) (U : Spaces S) : ℤ :=
  (a : ℤ) * (finrank ℂ (U true) : ℤ) - (b : ℤ) * (finrank ℂ (U false) : ℤ)

theorem slope_ne_zero {S : Finset Label} {a b : ℕ}
    (ha : size false S = a) (hb : size true S = b)
    (hc : a.Coprime b) (U : Spaces S) (hn : U ≠ ⊥) (hp : U ≠ ⊤) :
    slopeNumerator a b U ≠ 0 := by
  intro hz
  unfold slopeNumerator at hz
  have he : a * finrank ℂ (U true) = b * finrank ℂ (U false) := by
    exact_mod_cast sub_eq_zero.mp hz
  have hdim (t : Bool) : finrank ℂ (Fibre S t) = size t S := by
    simp [Fibre, size]
  have h₁ : finrank ℂ (U false) ≤ a :=
    (U false).finrank_le.trans (le_of_eq ((hdim false).trans ha))
  have h₂ : finrank ℂ (U true) ≤ b :=
    (U true).finrank_le.trans (le_of_eq ((hdim true).trans hb))
  rcases KroneckerCoprimeKingNumerator.equality_zero_or_full hc h₁ h₂ he.symm with
    ⟨hu, hv⟩ | ⟨hu, hv⟩
  · apply hn
    funext t
    cases t
    · exact Submodule.finrank_eq_zero.mp hu
    · exact Submodule.finrank_eq_zero.mp hv
  · apply hp
    funext t
    cases t
    · exact Submodule.eq_top_of_finrank_eq (hu.trans ((hdim false).trans ha).symm)
    · exact Submodule.eq_top_of_finrank_eq (hv.trans ((hdim true).trans hb).symm)

end BLMMRPrimitive.Flags
end
