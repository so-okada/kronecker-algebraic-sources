import KroneckerBLMMRTowerOrbit
import KroneckerBLMMRFlagComparison
import KroneckerQuotientHomeomorphism

/-!
# The final cut gives the full filtered orbit space

Once both tails are empty, every step omitted by the cut is the
whole fibre. The identity on representatives therefore descends to
a homeomorphism of the two quotients.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

private theorem top_after_cut {R : Finset Label} {K : Cut}
    (h : ∀ t, tail R K t = ∅) (t : Bool)
    {k : ℕ} (hk : K t ≤ k) : stepSpace R t k = ⊤ := by
  apply top_unique
  intro x _
  apply (mem_stepSpace t k x).mpr
  intro j hj
  have hm : j ∈ tail R K t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans hj.le⟩
  simp [h t] at hm

theorem end_homeomorph (m : ℕ) {R : Finset Label} {K : Cut}
    (h : ∀ t, tail R K t = ∅) :
    Nonempty (Partial m R K ≃ₜ orbit (centrallyStable m R)) := by
  rw [← central_locus_eq]
  refine ⟨KroneckerQuotientHomeomorphism.descend (rel m R K)
    (orbitRel {A : Blocks m R R | CentralStable A}) (Homeomorph.refl (Rep m R)) ?_⟩
  intro a b
  change Related K a b ↔ FilteredIso a.val b.val
  constructor
  · rintro ⟨g, hg, hi⟩
    refine ⟨g, ?_, hi⟩
    intro t k x
    by_cases hk : k < K t
    · exact hg t k hk x
    · simp [top_after_cut h t (le_of_not_gt hk)]
  · rintro ⟨g, hg, hi⟩
    exact ⟨g, fun t k _ x => hg t k x, hi⟩

end BLMMRPrimitive.Flags.Tower
end
