import KroneckerBLMMRFlagOrbits

/-!
# Local representatives over a pair of orbit spaces

The two choices of continuous representatives can be pulled back to
the same open neighbourhood of a pair of orbits.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

def LocalLifts {m : ℕ} {R : Finset Label} (U : Set (Blocks m R R)) : Prop :=
  ∀ x : orbit U, ∃ O : Set (orbit U), IsOpen O ∧ x ∈ O ∧
    ∃ a : O → U, Continuous a ∧ ∀ y, Quotient.mk (orbitRel U) (a y) = y.val

theorem LocalLifts.pair {m : ℕ} {S T : Finset Label}
    {U : Set (Blocks m S S)} {V : Set (Blocks m T T)}
    (hU : LocalLifts U) (hV : LocalLifts V) (x : orbit U × orbit V) :
    ∃ O : Set (orbit U × orbit V), IsOpen O ∧ x ∈ O ∧
      ∃ (a : O → U) (b : O → V), Continuous a ∧ Continuous b ∧ ∀ y,
        (Quotient.mk (orbitRel U) (a y), Quotient.mk (orbitRel V) (b y)) = y.val := by
  obtain ⟨P, hp, hxp, a, ha, ea⟩ := hU x.1
  obtain ⟨Q, hq, hxq, b, hb, eb⟩ := hV x.2
  let O : Set (orbit U × orbit V) := Prod.fst ⁻¹' P ∩ Prod.snd ⁻¹' Q
  have ho : IsOpen O := (hp.preimage continuous_fst).inter (hq.preimage continuous_snd)
  let p : O → P := fun y => ⟨y.val.1, y.property.1⟩
  let q : O → Q := fun y => ⟨y.val.2, y.property.2⟩
  have hc : Continuous p := continuous_subtypeVal.fst.subtype_mk _
  have hd : Continuous q := continuous_subtypeVal.snd.subtype_mk _
  refine ⟨O, ho, ⟨hxp, hxq⟩, a ∘ p, b ∘ q, ha.comp hc, hb.comp hd, ?_⟩
  intro y
  exact Prod.ext (ea (p y)) (eb (q y))

end BLMMRPrimitive.Flags
end
