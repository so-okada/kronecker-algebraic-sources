import KingWalterCoface

/-! A single sequence of model chains for the product with a fixed cycle.
Every face uses the same model in the preceding dimension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

variable (X : TopCat.{0}) (n : ℕ)

def readyPrism (k : ℕ) (z : (prismChains X k).X (n+k)) : Prop :=
  ((prismChains X (k+1)).sc (n+k)).g (faceSum X k (n+k) z) = 0 ∧
    prismProjection X (k+1) (n+k) (faceSum X k (n+k) z) = 0

abbrev prismStage (k : ℕ) := {z // readyPrism X n k z}

def firstPrism (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0) :
    prismStage X n 0 := by
  let w := fixedCycleLift X 0 n 0 z
  refine ⟨w,?_,faceSum_projection X 0 n w (Or.inl rfl)⟩
  let m := (ComplexShape.down ℕ).next n
  have hw : (prismChains X 0).d n m w = 0 := fixedCycleLift_cycle X 0 n 0 z hz
  change (prismChains X 1).d n m (faceSum X 0 n w) = 0
  rw [faceSum_boundary,hw,map_zero]

theorem extendPrism (k : ℕ) (z : prismStage X n k) :
    ∃ w : prismStage X n (k+1),
      (prismChains X (k+1)).d (n+k+1) (n+k) w.val = faceSum X k (n+k) z.val ∧
      prismProjection X (k+1) (n+k+1) w.val = 0 := by
  let : ContractibleSpace (simplexFactor (k+1)) := simplexFactor_contractible _
  obtain ⟨w,hw,hp⟩ := product_kernel_fill (simplexFactor (k+1)) X (n+k)
    (faceSum X k (n+k) z.val) z.property.1 z.property.2
  refine ⟨⟨w,?_,faceSum_projection X (k+1) (n+k+1) w (Or.inr hp)⟩,hw,hp⟩
  change (prismChains X (k+2)).d (n+k+1) ((ComplexShape.down ℕ).next (n+k+1))
    (faceSum X (k+1) (n+k+1) w) = 0
  change (prismChains X (k+1)).d (n+k+1) (n+k) w = faceSum X k (n+k) z.val at hw
  rw [ChainComplex.next_nat_succ,faceSum_boundary,hw,faceSum_twice]

def prismSequence (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0) :
    ∀ k, prismStage X n k :=
  Nat.rec (motive := prismStage X n) (firstPrism X n z hz)
    (fun k w => Classical.choose (extendPrism X n k w))

theorem coherent_prisms (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0) :
    ∃ w : ∀ k, (prismChains X k).X (n+k),
      w 0 = fixedCycleLift X 0 n 0 z ∧
      ∀ k, (prismChains X (k+1)).d (n+k+1) (n+k) (w (k+1)) = faceSum X k (n+k) (w k) ∧
        prismProjection X (k+1) (n+k+1) (w (k+1)) = 0 := by
  refine ⟨fun k => (prismSequence X n z hz k).val,rfl,fun k => ?_⟩
  exact Classical.choose_spec (extendPrism X n k (prismSequence X n z hz k))

end KingWalterExperiment
