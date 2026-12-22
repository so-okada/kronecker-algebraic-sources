import KingWalterDualGlue
import KingWalterDiagonalNeighborhood

/-! Testing rational homology duals of products on a section and
on all fibers. Normalization removes the part pulled back from the base. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem inducedQ_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (x : Homology X n) :
    inducedQ g n (inducedQ f n x) = inducedQ (f ≫ g) n x := by
  let F := (singularHomologyFunctor (ModuleCat ℚ) n).obj rationalCoefficients
  change F.map g (F.map f x) = F.map (f ≫ g) x
  rw [F.map_comp]
  rfl

theorem inducedQ_id (X : TopCat.{0}) (n : ℕ) (x : Homology X n) :
    inducedQ (𝟙 X) n x = x := by
  let F := (singularHomologyFunctor (ModuleCat ℚ) n).obj rationalCoefficients
  change F.map (𝟙 X) x = x
  rw [F.map_id]
  rfl

theorem inducedQ_homotopic {X Y : TopCat.{0}} (f g : X ⟶ Y)
    (h : f.hom.Homotopic g.hom) (n : ℕ) : inducedQ f n = inducedQ g n := by
  have H : TopCat.Homotopy f g := Classical.choice h
  exact congrArg ModuleCat.Hom.hom
    (H.congr_homologyMap_singularChainComplexFunctor rationalCoefficients n)

def toPoint (X : TopCat.{0}) : X ⟶ TopCat.of Unit :=
  TopCat.ofHom (ContinuousMap.const X ())

def toBase (X : TopCat.{0}) (F : Type) [TopologicalSpace F] : TopCat.of (X × F) ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

def atFiber (X : TopCat.{0}) (F : Type) [TopologicalSpace F] (x : X) :
    TopCat.of F ⟶ TopCat.of (X × F) :=
  TopCat.ofHom ⟨fun v => (x,v),continuous_const.prodMk continuous_id⟩

def atLevel (X : TopCat.{0}) {F : Type} [TopologicalSpace F] (p : F) :
    X ⟶ TopCat.of (X × F) :=
  TopCat.ofHom ⟨fun x => (x,p),continuous_id.prodMk continuous_const⟩

def fiberDetection (F : Type) [TopologicalSpace F] (n : ℕ) : Prop :=
  ∀ (X : TopCat.{0}) (p : F) (a : Dual ℚ (Homology (TopCat.of (X × F)) n)),
    (∀ z, a (inducedQ (atLevel X p) n z) = 0) →
    (∀ x z, a (inducedQ (atFiber X F x) n z) = 0) → a = 0

theorem fiber_kernel {F : Type} [TopologicalSpace F] {n : ℕ} (hf : fiberDetection F n)
    (X : TopCat.{0}) (p : F) (a : Dual ℚ (Homology (TopCat.of (X × F)) n))
    (ha : ∀ x z, inducedQ (toPoint (TopCat.of F)) n z = 0 →
      a (inducedQ (atFiber X F x) n z) = 0)
    (w : Homology (TopCat.of (X × F)) n) (hw : inducedQ (toBase X F) n w = 0) :
    a w = 0 := by
  let r := toBase X F ≫ atLevel X p
  let d := a - a.comp (inducedQ r n)
  have hd : d = 0 := by
    apply hf X p
    · intro z
      change a _ - a (inducedQ r n (inducedQ (atLevel X p) n z)) = 0
      rw [inducedQ_comp,show atLevel X p ≫ r = atLevel X p from rfl,sub_self]
    · intro x z
      let j : TopCat.of Unit ⟶ TopCat.of F := TopCat.ofHom (ContinuousMap.const Unit p)
      let π := toPoint (TopCat.of F)
      have hz : inducedQ π n (z - inducedQ j n (inducedQ π n z)) = 0 := by
        rw [map_sub,inducedQ_comp j,show j ≫ π = 𝟙 (TopCat.of Unit) from rfl,inducedQ_id,sub_self]
      have he := ha x _ hz
      rw [map_sub,map_sub,inducedQ_comp π,inducedQ_comp] at he
      change a _ - a (inducedQ r n (inducedQ (atFiber X F x) n z)) = 0
      rw [inducedQ_comp]
      exact he
  have he := DFunLike.congr_fun hd w
  change a w - a (inducedQ (toBase X F ≫ atLevel X p) n w) = 0 at he
  rw [← inducedQ_comp,hw,map_zero,map_zero,sub_zero] at he
  exact he

end KingWalterExperiment
