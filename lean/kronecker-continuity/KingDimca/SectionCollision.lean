import ClosedChart
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Collisions of sections

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {n k : ℕ} {B H D : Set (Fin n → ℝ)}

/-- A cylinder over a closed base is closed in ambient coordinates. -/
theorem closed_base_cylinder (hd : IsClosed D) :
    Topology.IsClosedEmbedding (cylinder D) := by
  refine ⟨isEmbedding_cylinder, ?_⟩
  rw [range_cylinder]
  have ct : Continuous (fun z : Fin (n + 1) → ℝ => Fin.tail z) :=
    continuous_pi fun i => continuous_apply i.succ
  exact hd.preimage ct

/-- In ambient coordinates, extension gives exactly the graph closure,
even at points admitting several approaches through the cell. -/
theorem extended_graph_closure (v : Fin k → B → ℝ)
    (g : Fin k → C(↥(closure (B ∩ H)), ℝ))
    (hg : ∀ i (x : closure (B ∩ H)) (h : x.val ∈ B), g i x = v i ⟨x.val, h⟩)
    (i : Fin k) :
    cylinder (closure (B ∩ H)) '' sectionSet (fun j x => g j x) i =
      closure ((cylinder B '' sectionSet v i) ∩ Fin.tail ⁻¹' H) := by
  let A := closure (B ∩ H)
  let U := (Subtype.val : A → Fin n → ℝ) ⁻¹' (B ∩ H)
  let f := fun x : A => cylinder A (x, g i x)
  have cf : Continuous f := continuous_cylinder.comp (continuous_id.prodMk (g i).continuous)
  apply Subset.antisymm
  · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
    change g i x = t at ht
    subst t
    have sub : f '' U ⊆ (cylinder B '' sectionSet v i) ∩ Fin.tail ⁻¹' H := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨(⟨y.val, hy.1⟩, g i y), (hg i y hy.1).symm, rfl⟩, hy.2⟩
    exact closure_mono sub (image_closure_subset_closure_image cf
      ⟨x, dense_in_closed_cell (B ∩ H) x, rfl⟩)
  · apply closure_minimal _ ((closed_base_cylinder isClosed_closure).isClosedMap _
      (isClosed_sectionSet (θ := fun j x => g j x) (g i).continuous))
    rintro _ ⟨⟨⟨x, t⟩, ht, rfl⟩, hh⟩
    let y : A := ⟨x.val, subset_closure ⟨x.property, hh⟩⟩
    exact ⟨(y, t), (hg i y x.property).trans ht, rfl⟩

theorem extended_graph_semi {v : Fin k → B → ℝ} (st : IsSemialgebraicStack B v)
    (hs : IsSemialgebraic H) (g : Fin k → C(↥(closure (B ∩ H)), ℝ))
    (hg : ∀ i (x : closure (B ∩ H)) (h : x.val ∈ B), g i x = v i ⟨x.val, h⟩)
    (i : Fin k) :
    IsSemialgebraic (cylinder (closure (B ∩ H)) '' sectionSet (fun j x => g j x) i) := by
  rw [extended_graph_closure v g hg i]
  exact ((st.isSemialgebraic_sectionSet i).inter hs.preimage_tail).closure

/-- Project the intersection of two graphs. This retains the base constraint
and does not add points outside the chart. -/
theorem collision_projection (g : Fin k → D → ℝ) (i j : Fin k) :
    Subtype.val '' {x : D | g i x = g j x} =
      Fin.tail '' ((cylinder D '' sectionSet g i) ∩ (cylinder D '' sectionSet g j)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨cylinder D (y, g j y), ⟨⟨(y, g j y), hy, rfl⟩, ⟨(y, g j y), rfl, rfl⟩⟩, rfl⟩
  · rintro ⟨z, ⟨ha, hb⟩, rfl⟩
    obtain ⟨h, he⟩ := mem_image_cylinder.mp ha
    obtain ⟨_, he'⟩ := mem_image_cylinder.mp hb
    exact ⟨⟨_, h⟩, (mem_sectionSet.mp he).trans (mem_sectionSet.mp he').symm, rfl⟩

theorem collision_semi (g : Fin k → D → ℝ)
    (hs : ∀ i, IsSemialgebraic (cylinder D '' sectionSet g i)) (i j : Fin k) :
    IsSemialgebraic (Subtype.val '' {x : D | g i x = g j x}) := by
  rw [collision_projection]
  exact ((hs i).inter (hs j)).image_comp Fin.succ

end KingDimcaExperiment

#print axioms KingDimcaExperiment.closed_base_cylinder
#print axioms KingDimcaExperiment.extended_graph_closure
#print axioms KingDimcaExperiment.extended_graph_semi
#print axioms KingDimcaExperiment.collision_projection
#print axioms KingDimcaExperiment.collision_semi
