import KroneckerBLMMRFlagChartCover
import KroneckerBLMMRFlagPatch
import KroneckerBLMMRFlagSections
import KroneckerBLMMREulerCompactBase

/-!
# Local triviality over a compact product of factor quotients

This result requires no atlas or contractibility assumptions. It gives
an open product neighbourhood over every point, commuting with the
projection to the two factor orbits.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem factorMap_bundle (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (he : S ∪ T = R) (D : locus m w c S) (E : locus m w c T)
    [CompactSpace (orbit (locus m w c S) × orbit (locus m w c T))] :
    Continuous (factorMap hw hg ht he (m := m)) ∧
      ∀ x : orbit (locus m w c S) × orbit (locus m w c T),
        ∃ U : Set (orbit (locus m w c S) × orbit (locus m w c T)), IsOpen U ∧ x ∈ U ∧
          ∃ e : (factorMap hw hg ht he ⁻¹' U : Set (orbit (nonsplit m w c R T))) ≃ₜ
            (U × lines (finrank ℂ (ExtensionSpace D.val E.val))),
            ∀ y, (e y).1.val = factorMap hw hg ht he y.val := by
  let := lines_compact (finrank ℂ (ExtensionSpace D.val E.val))
  let := nonsplit_t2 m hw hg ht he
  let := locus_t2 m hw ht.1 c
  let := locus_t2 m hw ht.2.1 c
  apply locally_product_of_compact
  intro x
  obtain ⟨O,ho,hx,hp⟩ := local_blocks hw hg ht
    (local_lifts_locus m hw ht.1 c) (local_lifts_locus m hw ht.2.1 c) D E x
  refine ⟨O,ho,hx,?_⟩
  intro K hk hK
  obtain ⟨P,hP⟩ := hp.restrict hk
  exact P.compact_patch hw hg ht he hP hK

end BLMMRPrimitive.Flags
end
