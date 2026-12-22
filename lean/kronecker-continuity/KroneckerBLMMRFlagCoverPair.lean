import KroneckerBLMMRFlagChartCover
import KroneckerBLMMRFlagAtlasPair

/-!
# Fine covers of products

Fix a point in the first factor. A finite refinement along the second
factor gives a common open neighbourhood of the point by intersection.
After refining these neighbourhoods in the first factor, only finitely
many covers of the second factor need a simultaneous refinement.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem fine_tube (b : FineCovers Y) (O : X × Y → Set (X × Y))
    (ho : ∀ z, IsOpen (O z)) (hm : ∀ z, z ∈ O z) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y : Y, ∃ (V : Set Y) (z : X × Y), IsOpen V ∧ y ∈ V ∧ U ×ˢ V ⊆ O z := by
  classical
  have rect (y : Y) : ∃ (U : Set X) (V : Set Y),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧ U ×ˢ V ⊆ O (x, y) :=
    mem_nhds_prod_iff'.mp ((ho (x, y)).mem_nhds (hm (x, y)))
  choose U V hu hx hv hy hsub using rect
  obtain ⟨B, hB⟩ := b V hv hy
  choose y K hpatch _hk hK using hB
  refine ⟨⋂ i, U (y i), isOpen_iInter_of_finite (fun i => hu (y i)),
    Set.mem_iInter.mpr (fun i => hx (y i)), ?_⟩
  intro u
  obtain ⟨i, hi⟩ := B.cover u
  refine ⟨B.patch i, (x, y i), B.isOpen i, hi, ?_⟩
  intro p hp
  exact hsub (y i) ⟨Set.mem_iInter.mp hp.1 i, hK i (hpatch i hp.2)⟩

theorem FineCovers.pair (a : FineCovers X) (b : FineCovers Y) : FineCovers (X × Y) := by
  classical
  intro O ho hm
  choose U hu hx hrect using fine_tube b O ho hm
  obtain ⟨A, hA⟩ := a U hu hx
  choose x K hpatch hk hK using hA
  choose V z hv hy hsub using fun (i : Fin A.n) (y : Y) => hrect (x i) y
  let W : Y → Set Y := fun y => ⋂ i, V i y
  have hw (y : Y) : IsOpen (W y) := isOpen_iInter_of_finite fun i => hv i y
  have hw' (y : Y) : y ∈ W y := Set.mem_iInter.mpr fun i => hy i y
  obtain ⟨B, hB⟩ := b W hw hw'
  obtain ⟨C, hC⟩ := A.pair B
  refine ⟨C, ?_⟩
  intro k
  obtain ⟨i, j, hp⟩ := hC k
  obtain ⟨y, T, hb, ht, hT⟩ := hB j
  refine ⟨z i y, K i ×ˢ T, ?_, (hk i).prod ht, ?_⟩
  · rw [hp]
    intro p h
    exact ⟨hpatch i h.1, hb h.2⟩
  · intro p h
    exact hsub i y ⟨hK i h.1, Set.mem_iInter.mp (hT h.2) i⟩

end BLMMRPrimitive.Flags
