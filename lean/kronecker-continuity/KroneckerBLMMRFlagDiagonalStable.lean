import KroneckerBLMMRFlagDiagonal
import KroneckerBLMMRFlagIntervalsAdapted

/-!
# Stability of the diagonal blocks

Both interval tests are transported along order isomorphisms. This
works for either orientation of the wall and any choice of adapted
coordinates.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {U : Spaces R} {d : Adapted R S T U}
    {A : Blocks m R R} {B : Blocks m S S} {C : Blocks m T T} {u : Blocks m S T}

theorem Adapted.Triangular.wall (h : d.Triangular A B C u) (ht : Tied L w c S T)
    (he : S ∪ T = R) (hj : jumps U = T) : WallSubobject w c A U := by
  have hs := ht.right_slope
  rw [he] at hs
  refine ⟨h.invariant,?_,?_,by rw [hj,hs]⟩
  · intro hz
    obtain ⟨i,hi⟩ := (mem_family.mp ht.2.1).2
    have hp : 0 < size i.1 (jumps U) := by
      rw [hj]
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    rw [size_jumps, hz] at hp
    simp at hp
  · intro hz
    obtain ⟨i,hi⟩ := (mem_family.mp ht.1).2
    have hR : i ∈ R := he ▸ Finset.mem_union_left T hi
    rw [hz,jumps_top] at hj
    exact Finset.disjoint_left.mp ht.2.2.1 hi (hj ▸ hR)

theorem Adapted.Triangular.stable_iff (h : d.Triangular A B C u) (ht : Tied L w c S T)
    (he : S ∪ T = R) (hj : jumps U = T) :
    StableFactors w c A U ↔ SlopeStable w c B ∧ SlopeStable w c C := by
  have hs := ht.left_slope
  rw [he] at hs
  have hd := ht.2.2.1
  constructor
  · intro hf
    constructor
    · intro V hi hn hp
      obtain ⟨hl,hu⟩ := (d.upper_proper V).mpr ⟨hn,hp⟩
      have hv := hf.2.2 _ ((h.upper_invariant V).mpr hi) hl hu
      rwa [d.quotient_jumps hd he hj,← hs] at hv
    · intro V hi hn hp
      obtain ⟨hl,hu⟩ := (d.lower_proper V).mpr ⟨hn,hp⟩
      have hv := hf.2.1 _ ((h.lower_invariant V).mpr hi) hl hu
      rwa [d.jumps_lower,hj] at hv
  · rintro ⟨hb,hc⟩
    refine ⟨h.wall ht he hj,?_,?_⟩
    · intro W hi hn hp
      obtain ⟨V,hV⟩ := d.lowerEquiv.surjective ⟨W,hp.le⟩
      have eq : d.lower V = W := congrArg Subtype.val hV
      rw [← eq] at hi hn hp ⊢
      obtain ⟨hv,hv'⟩ := (d.lower_proper V).mp ⟨hn,hp⟩
      rw [d.jumps_lower,hj]
      exact hc V ((h.lower_invariant V).mp hi) hv hv'
    · intro W hi hn hp
      obtain ⟨V,hV⟩ := d.upperEquiv.surjective ⟨W,hn.le⟩
      have eq : d.upper V = W := congrArg Subtype.val hV
      rw [← eq] at hi hn hp ⊢
      obtain ⟨hv,hv'⟩ := (d.upper_proper V).mp ⟨hn,hp⟩
      rw [d.quotient_jumps hd he hj,← hs]
      exact hb V ((h.upper_invariant V).mp hi) hv hv'

end BLMMRPrimitive.Flags
end
