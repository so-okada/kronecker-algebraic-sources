import KroneckerBLMMRFlagConvexAxis
import KroneckerBLMMRSmoothCovers
import KroneckerBLMMRFlagPairLaw

/-!
# Ordinary Euler additivity at the actual flag walls

In either orientation the opposite stability condition cuts out
the open complement of the nonsplit locus. The same calculation
supplies the two covers for the chamber law.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace BLMMRPrimitive.Flags
open KroneckerScopedModuli

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem side_cover (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) :
    let X := side m w c R S
    let Y := side m w c R T
    AdaptedCover (orbit X) (orbit (X \ (X ∩ Y))) (orbit (X ∩ Y)) := by
  let X := side m w c R S
  let Y := side m w c R T
  obtain ⟨H,hz,hy,cx⟩ := side_axis m hw hg ht he
  let : CompactSpace (orbit X) := cx
  let : T2Space (orbit X) := side_t2 m hw hg ht he
  have heq : X \ (X ∩ Y) = X \ Y := by
    ext z
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  obtain ⟨hv,ha,hc⟩ := wall_orbit_pieces (saturated_side m w c R S)
    (saturated_side m w c R T) (hy.preimage continuous_subtypeVal)
  change AdaptedCover (orbit X) (orbit (X \ (X ∩ Y))) (orbit (X ∩ Y))
  rw [heq]
  exact AxisAt.cover (a := orbitInclusion ((fun _ h => h.1) : X \ Y ⊆ X)) hz H ha hv hc

theorem adapted_walls (m : ℕ) (hw : Decreasing L w) (hg : Generic L w) :
    AdaptedWalls m L w := by
  intro c S T ht hr _ _
  obtain ⟨fa,fb⟩ := factor_covers m hw hg ht hr
  refine ⟨fa,fb,fun _ => side_cover (m := m) hw hg ht rfl,?_⟩
  intro _
  have h := side_cover (m := m) hw hg ht.flip (Finset.union_comm T S)
  dsimp only at h
  rw [Set.inter_comm] at h
  exact h

theorem analytic_chamber_law (G : Geometry) (m : ℕ) (hw : Decreasing L w) (hg : Generic L w) :
    ChamberLaw m L w (values m L w) :=
  (adapted_walls m hw hg).law G hw hg

end BLMMRPrimitive.Flags
end
