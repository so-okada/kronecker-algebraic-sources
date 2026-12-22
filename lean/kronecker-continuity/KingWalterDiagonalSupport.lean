import KingWalterFaceSupport
import KingWalterDiagonalNeighborhood
import KingWalterDiagonalContraction

/-! Multiplication by a class supported on the diagonal identifies the two
pullbacks for any product represented by the Alexander–Whitney formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

open KroneckerScopedModuli KroneckerApplicationScope

def RepresentsAll (X : TopCat.{0}) (c : AllCochains X) (a : TotalDual X) : Prop :=
  ∀ n, RepresentsDual ((ratChains X).sc n) (a n) (c n)

def realizesFaces (X : TopCat.{0}) (m : DualProduct X) : Prop :=
  ∀ (c d : AllCochains X) (a b : TotalDual X), RepresentsAll X c a → RepresentsAll X d b →
    RepresentsAll X (faceProduct X c d) (m a b)

theorem vanishing_product (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hu : ∀ x : X, x ∈ U ∨ x ∈ V)
    (m : DualProduct X) (hm : realizesFaces X m)
    (a b : TotalDual X) (ha : pullDual (inclusionQ X U) a = 0)
    (hb : pullDual (inclusionQ X V) b = 0) : m a b = 0 := by
  choose c hc hcu using fun n => supported_cochain X U n a (congrFun ha n)
  choose d hd hdv using fun n => supported_cochain X V n b (congrFun hb n)
  funext n
  exact two_support_zero X U V ho hv hu n _ _ (hm c d a b hc hd n)
    (faceProduct_avoids X U c d (Or.inl hcu) n)
    (faceProduct_avoids X V c d (Or.inr hdv) n)

def outsideDiagonal (Y : TopCat.{0}) : Set (squareSpace Y) := {p | p.1 ≠ p.2}

theorem diagonal_multiplication (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D)
    (m : DualProduct (squareSpace (canonical D))) (hm : realizesFaces _ m)
    (δ : TotalDual (squareSpace (canonical D)))
    (hs : pullDual (inclusionQ _ (outsideDiagonal (canonical D))) δ = 0) (a : TotalDual (canonical D)) :
    m δ (pullDual (firstMap (canonical D)) a) = m δ (pullDual (secondMap (canonical D)) a) := by
  obtain ⟨V,hv,hd,he⟩ := canonical_neighborhood D ha hz hb hi
  let Y := canonical D
  let : T2Space Y :=
    KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
  have ho : IsOpen (outsideDiagonal Y) := isOpen_ne_fun continuous_fst continuous_snd
  have hu (x : squareSpace Y) : x ∈ outsideDiagonal Y ∨ x ∈ V := by
    rcases x with ⟨x,y⟩
    by_cases h : x = y
    · subst y
      exact Or.inr (hd x)
    · exact Or.inl h
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply vanishing_product _ _ _ ho hv hu m hm _ _ hs
  rw [map_sub]
  exact sub_eq_zero.mpr (he a)

end KingWalterExperiment
