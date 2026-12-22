import KroneckerBLMMRFlagPerturb
import KingWalterCompact

/-!
# A compact set of weakly stable representatives

Perturb the weight at a vertex of dimension one and saturate a compact
set of representatives by the unitary group. The resulting compact set
meets every orbit stable for the original weight. Every point in the
set satisfies all the original weak inequalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace BLMMRPrimitive.Flags
open KroneckerPublishedModuli KingWalterExperiment Module
open KroneckerFiniteQuiverHom (Representation Subrep Stable weight)

private theorem weak_bound {V : Type} [Fintype V] {d e : V → ℕ} {w : V → ℤ}
    (hb : (∑ v, w v * (d v : ℤ)) = 0) (he : e ≤ d)
    (hs : 0 < ∑ v, e v → (∑ v, e v) < ∑ v, d v → (∑ v, w v * (e v : ℤ)) ≤ 0) :
    (∑ v, w v * (e v : ℤ)) ≤ 0 := by
  by_cases hz : e = 0
  · simp [hz]
  by_cases hf : e = d
  · exact le_of_eq (by rw [hf, hb])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
  exact hs (lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum
    (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    (Finset.sum_lt_sum (fun v _ => he v) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (he j) hj⟩)

theorem compact_weak_representatives (D : Datum) (ha : Acyclic D) (hb : Balanced D)
    (u : D.V) (hu : D.dimension u = 1) :
    ∃ K : Set (RepSpace D), IsCompact K ∧
      (∀ M ∈ K, ∀ W : Subrep (KroneckerRingQuiverFamilies.toRepresentation
        D.source D.target D.dimension M), weight D.weight W ≤ 0) ∧
      ∀ M, stableAt D M → ∃ g : BasisChanges D,
        ∀ Q ∈ rotations D, rotate D Q (basisAction D g M) ∈ K := by
  obtain ⟨w, hw, hi, sign⟩ := perturb D hb u hu
  let D' : Datum := { D with weight := w }
  have bound {R : Representation D.source D.target D.dimension} (W : Subrep R) :
      (fun v => finrank ℂ (W.space v)) ≤ D.dimension := by
    intro v
    simpa [KroneckerFiniteQuiverHom.Space] using (W.space v).finrank_le
  obtain ⟨K,hK,hs,hm⟩ := compact_representatives D' ha hw hi
  refine ⟨(fun p : FrameMatrices D × RepSpace D => rotate D p.1 p.2) '' (rotations D ×ˢ K),
    ((compact_rotations D).prod hK).image (continuous_rotate D), ?_, ?_⟩
  · rintro _ ⟨⟨Q,M⟩,⟨hQ,hM⟩,rfl⟩ W
    have ht := stable_rotate D' hQ (hs M hM)
    apply weak_bound (w := D.weight) hb (bound W)
    intro hn hp
    exact (sign _ (bound W)).2 (ht.2 W hn hp)
  · intro M hM
    have ht : stableAt D' M := by
      refine ⟨hw, ?_⟩
      intro W hn hp
      exact (sign _ (bound W)).1 (hM.2 W hn hp)
    obtain ⟨g,hg⟩ := hm M ht
    exact ⟨g,fun Q hQ => ⟨(Q,basisAction D g M),⟨hQ,hg⟩,rfl⟩⟩

end BLMMRPrimitive.Flags
