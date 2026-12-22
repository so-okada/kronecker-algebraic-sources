import KroneckerBLMMREulerAdaptedConvex
import KroneckerBLMMRFlagOrbitMap
import KroneckerBLMMREulerGeometry

/-!
# Additivity on orbit spaces from finite charts for a pair

A chart intersection has a convex model, with the closed subset given
by the vanishing of the second coordinate. The normal dimensions can
vary between intersections. No neighbourhood retraction is used.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R : Finset Label} {X D : Set (Blocks m R R)}

def PairCover (X D : Set (Blocks m R R)) : Prop :=
  ∃ (hd : D ⊆ X) (n : ℕ) (U : Fin n → Set (orbit X)),
    (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    ∀ s : Finset (Fin n), s.Nonempty →
      ConvexPatch (orbitInclusion ((fun _ h => h.1) : X \ D ⊆ X)) (orbitInclusion hd)
        (⋂ i ∈ s, U i : Set (orbit X))

theorem PairCover.adapted (h : PairCover X D) :
    AdaptedCover (orbit X) (orbit (X \ D)) (orbit D) := by
  obtain ⟨hd,n,U,ho,hc,hp⟩ := h
  let a := orbitInclusion ((fun _ h => h.1) : X \ D ⊆ X)
  let v := orbitInclusion hd
  have had (s : Finset (Fin n)) (hs : s.Nonempty) :
      AdaptedPatch a v (⋂ i ∈ s, U i : Set (orbit X)) := (hp s hs).adapted
  let A : GoodAtlas (orbit X) := ⟨n,U,ho,hc,by
    intro s hs
    rcases had s hs with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1⟩
  exact ⟨a,v,A,continuous_orbitInclusion _,continuous_orbitInclusion _,had⟩

theorem PairCover.add (hd : D ⊆ X) (h : (X \ D).Nonempty → PairCover X D) :
    orbitEuler X = orbitEuler D + orbitEuler (X \ D) := by
  by_cases hn : (X \ D).Nonempty
  · obtain ⟨i,j,hx,ha,hv⟩ := (h hn).adapted.euler
    rw [orbitEuler_of_hasEuler hx,orbitEuler_of_hasEuler ha,orbitEuler_of_hasEuler hv,add_comm]
  · have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hx : X = D := Set.Subset.antisymm (Set.sdiff_eq_empty.mp he) hd
    rw [he,orbitEuler_empty,add_zero,hx]

end BLMMRPrimitive.Flags
end
