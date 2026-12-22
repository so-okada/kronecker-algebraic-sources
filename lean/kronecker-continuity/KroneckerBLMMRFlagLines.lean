import KroneckerBLMMREulerAtlas
import KingWalterThin

/-!
# The canonical space of lines as a quotient of nonzero vectors

The one-by-one matrix coordinates identify nonzero vectors with stable
families, including the empty case in dimension zero. Composing with
the canonical orbit projection gives the quotient topology. Its fibres
are precisely the nonzero scalar orbits.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerCanonicalKroneckerModuli KroneckerRingQuiverFamilies
open KingWalterExperiment

def toLines (n : ℕ) : {v : Fin n → ℂ // v ≠ 0} → lines n :=
  KroneckerCanonicalStableOrbit.project (source n) (target n)
    (dimension 1 1) (character 1 1) ∘ thinEquiv n

theorem toLines_quotient (n : ℕ) : Topology.IsQuotientMap (toLines n) := by
  have h : Topology.IsQuotientMap (KroneckerCanonicalStableOrbit.project
      (source n) (target n) (dimension 1 1) (character 1 1)) :=
    isQuotientMap_quotient_mk'
  exact h.comp (thinEquiv n).isQuotientMap

theorem toLines_eq {n : ℕ} (v w : {v : Fin n → ℂ // v ≠ 0}) :
    toLines n v = toLines n w ↔ ∃ r : ℂ, r ≠ 0 ∧ v.val = r • w.val := by
  rw [eq_comm]
  refine (KroneckerCanonicalStableOrbit.project_eq_iff (source n) (target n)
    (dimension 1 1) (character 1 1) (thinEquiv n w) (thinEquiv n v)).trans ?_
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨r, he⟩ := gauge_factor (thinMatrix w.val) g
    change gauge (source n) (target n) (dimension 1 1) g (thinMatrix w.val) =
      thinMatrix v.val at hg
    rw [hg] at he
    change ∀ i, v.val i = r * w.val i at he
    have h : v.val = r • w.val := funext he
    refine ⟨r, ?_, h⟩
    intro hr
    apply v.property
    rw [h, hr, zero_smul]
  · rintro ⟨r, hr, h⟩
    exact scale_gauge w v r hr (fun i => congrFun h i)

end BLMMRPrimitive.Flags
end
