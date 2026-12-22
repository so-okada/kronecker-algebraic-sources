import KingWalterSingularSupports

/-! Gluing rational singular homology duals, degree by degree, using
the exact sum map of the pinned two-open Mayer–Vietoris sequence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

variable (X : TopCat.{0}) (U V : Set X)

def overlapLeft : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
  subspaceInclusion X (show U ∩ V ⊆ U from Set.inter_subset_left)

def overlapRight : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of V :=
  subspaceInclusion X (show U ∩ V ⊆ V from Set.inter_subset_right)

abbrev inducedQ {Y Z : TopCat.{0}} (f : Y ⟶ Z) (n : ℕ) :
    Homology Y n →ₗ[ℚ] Homology Z n :=
  (((singularHomologyFunctor (ModuleCat ℚ) n).obj rationalCoefficients).map f).hom

theorem glue_degree (ho : IsOpen U) (hv : IsOpen V) (hu : ∀ x : X, x ∈ U ∨ x ∈ V)
    (n : ℕ) (a : Dual ℚ (Homology (TopCat.of U) n)) (b : Dual ℚ (Homology (TopCat.of V) n))
    (he : ∀ z, a (inducedQ (overlapLeft X U V) n z) = b (inducedQ (overlapRight X U V) n z)) :
    ∃ c : Dual ℚ (Homology X n), (∀ x, c (inducedQ (inclusionQ X U) n x) = a x) ∧
      ∀ y, c (inducedQ (inclusionQ X V) n y) = b y := by
  let S : (Homology (TopCat.of U) n × Homology (TopCat.of V) n) →ₗ[ℚ] Homology X n :=
    singularMayerVietorisSumMap rationalCoefficients X U V n
  let D : Homology (TopCat.of (U ∩ V : Set X)) n →ₗ[ℚ]
      (Homology (TopCat.of U) n × Homology (TopCat.of V) n) :=
    singularMayerVietorisDifferenceMap rationalCoefficients X U V n
  have hex : Function.Exact D S :=
    singularMayerVietoris_exact_sum rationalCoefficients X U V ho hv hu n
  let d := a.coprod b
  have hk : LinearMap.ker S ≤ LinearMap.ker d := by
    intro p hp
    obtain ⟨z,rfl⟩ := (hex p).mp hp
    change a (inducedQ (overlapLeft X U V) n z) + b (-inducedQ (overlapRight X U V) n z) = 0
    rw [map_neg,he,add_neg_cancel]
  obtain ⟨c,hc⟩ := factor_dual S d hk
  have h (x : Homology (TopCat.of U) n) (y : Homology (TopCat.of V) n) :
      c (inducedQ (inclusionQ X U) n x + inducedQ (inclusionQ X V) n y) = a x + b y :=
    hc (x,y)
  refine ⟨c,fun x => ?_,fun y => ?_⟩
  · simpa only [map_zero,add_zero] using h x 0
  · simpa only [map_zero,zero_add] using h 0 y

theorem glue_dual (ho : IsOpen U) (hv : IsOpen V) (hu : ∀ x : X, x ∈ U ∨ x ∈ V)
    (a : TotalDual (TopCat.of U)) (b : TotalDual (TopCat.of V))
    (he : pullDual (overlapLeft X U V) a = pullDual (overlapRight X U V) b) :
    ∃ c : TotalDual X, pullDual (inclusionQ X U) c = a ∧ pullDual (inclusionQ X V) c = b := by
  choose c hc hd using fun n => glue_degree X U V ho hv hu n (a n) (b n)
    (fun z => DFunLike.congr_fun (congrFun he n) z)
  exact ⟨c,funext fun n => LinearMap.ext (hc n),funext fun n => LinearMap.ext (hd n)⟩

end KingWalterExperiment
