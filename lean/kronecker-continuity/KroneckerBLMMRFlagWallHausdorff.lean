import KroneckerBLMMRFlagHausdorff
import KroneckerBLMMRFlagOpen
import KroneckerBLMMRFlagNonsplit
import KroneckerBLMMRFlagOrbitMap

/-!
# Hausdorff orbit spaces at a simple wall

Each side is a stable locus at a nearby regular parameter. The nonsplit
locus embeds set-theoretically into one side after passage to orbits.
Continuity of this injection suffices for Hausdorff separation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

variable {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem side_t2 (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) :
    T2Space (orbit (side m w c R S)) := by
  subst R
  obtain ⟨x,y,hxc,hcy,hx,hy,h₁,h₂⟩ := regular_neighbors L w c
  have hst : S ∪ T ∈ family L := by
    obtain ⟨hs, hne⟩ := mem_family.mp ht.1
    exact mem_family.mpr ⟨Finset.union_subset hs (mem_family.mp ht.2.1).1,
      hne.mono Finset.subset_union_left⟩
  rcases lt_or_gt_of_ne (hg.transverse ht) with hr | hr
  · have h := (adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht.flip hr).1
    rw [Finset.union_comm T S] at h
    rw [← h]
    exact locus_t2 m hw hst x
  · rw [← (adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht hr).2]
    exact locus_t2 m hw hst y

theorem nonsplit_t2 (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (he : S ∪ T = R) :
    T2Space (orbit (nonsplit m w c R T)) := by
  subst R
  let : T2Space (orbit (side m w c (S ∪ T) S)) := side_t2 m hw hg ht rfl
  have h : nonsplit m w c (S ∪ T) T ⊆ side m w c (S ∪ T) S := by
    rw [← changed_eq_nonsplit m hw hg ht]
    exact fun _ hx => hx.1
  exact T2Space.of_injective_continuous (orbitInclusion_injective h)
    (continuous_orbitInclusion h)

end BLMMRPrimitive.Flags
end
