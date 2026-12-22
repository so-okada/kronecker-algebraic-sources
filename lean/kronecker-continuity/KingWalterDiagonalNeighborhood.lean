import KingWalterConvexMoves
import KingWalterNormalChart
import KingWalterCompact
import KingWalterSingularDual
import StableQuotientTopology

/-! On a single open neighborhood of the whole diagonal the two projections
are homotopic and induce identical maps on the actual singular homology duals. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X]

open KroneckerScopedModuli KroneckerApplicationScope CategoryTheory AlgebraicTopology

theorem local_move_of_chart [CompactSpace X] [T2Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set X} {B : Set E}
    (hu : IsOpen U) (hb : Convex ℝ B) (e : U ≃ₜ B) (x : X) (hx : x ∈ U) :
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ Moves A := by
  obtain ⟨A,ha,hx',hs,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) hu (Set.singleton_subset_iff.mpr hx)
  obtain ⟨w,hw,_,ht,hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hc hu hs
  exact ⟨A,ha,hx' (Set.mem_singleton x),moves_chart hu hb e w ht hr
    (fun _ hy => hw (subset_closure hy))⟩

theorem projections_homotopic (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}}
    [T2Space Y] (P : Presentation D Y) (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) :
    ∃ U : Set (Y × Y), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧
      (onSecond U).Homotopic (onFirst U) := by
  let : CompactSpace Y := presentation_compact D ha hb hi P
  apply moves_compact
  intro y
  obtain ⟨M,rfl⟩ := P.quotient.surjective y
  obtain ⟨F,hF⟩ := tangent_splitting D M.val
  obtain ⟨O,B,ho,hm,_,_,hc,a,_⟩ := normal_chart D hz P M F hF
  exact local_move_of_chart ho hc a _ hm

theorem pull_homotopic {Y Z : TopCat.{0}} (f g : Y ⟶ Z) (h : TopCat.Homotopy f g) :
    pullDual f = pullDual g := by
  apply LinearMap.ext
  intro a
  funext n
  apply LinearMap.ext
  intro v
  let F := (singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)
  have he : F.map f = F.map g :=
    h.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) n
  change a n ((F.map f).hom v) = a n ((F.map g).hom v)
  rw [he]

def includeNeighborhood (Y : TopCat.{0}) (U : Set (Y × Y)) : TopCat.of U ⟶ squareSpace Y :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

theorem canonical_neighborhood (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D) :
    ∃ U : Set (canonical D × canonical D), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧
      ∀ a, pullDual (includeNeighborhood (canonical D) U) (pullDual (firstMap (canonical D)) a) =
        pullDual (includeNeighborhood (canonical D) U) (pullDual (secondMap (canonical D)) a) := by
  let : T2Space (canonical D) :=
    KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
  obtain ⟨U,ho,hd,hh⟩ := projections_homotopic D hz
    (KroneckerScopedCanonicalGeometry.canonicalPresentation D) ha hb hi
  refine ⟨U,ho,hd,fun a => ?_⟩
  let i := includeNeighborhood (canonical D) U
  have h : TopCat.Homotopy (i ≫ secondMap (canonical D)) (i ≫ firstMap (canonical D)) :=
    Classical.choice hh
  rw [← pullDual_comp,← pullDual_comp]
  exact DFunLike.congr_fun (pull_homotopic _ _ h).symm a

end KingWalterExperiment
