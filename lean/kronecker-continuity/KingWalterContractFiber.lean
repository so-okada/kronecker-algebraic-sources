import KingWalterProductFiber

/-! Contraction of either side of a suspension inside a product,
with the base coordinate fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem maps_to_contractible {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace B] (f g : C(A,B)) : f.Homotopic g := by
  obtain ⟨b,hb⟩ := id_nullhomotopic B
  have hf : f.Homotopic (ContinuousMap.const A b) := hb.comp (.refl f)
  have hg : g.Homotopic (ContinuousMap.const A b) := hb.comp (.refl g)
  exact hf.trans hg.symm

theorem contractible_image_zero {X Y : TopCat.{0}} [ContractibleSpace Y]
    (f : X ⟶ Y) (n : ℕ) (z : Homology X n) (h : inducedQ (toPoint X) n z = 0) :
    inducedQ f n z = 0 := by
  let b : Y := Classical.choice (inferInstance : Nonempty Y)
  let j : TopCat.of Unit ⟶ Y := TopCat.ofHom (ContinuousMap.const Unit b)
  rw [inducedQ_homotopic f (toPoint X ≫ j) (maps_to_contractible _ _),
    ← inducedQ_comp,h,map_zero]

variable (X : TopCat.{0}) {F : Type} [TopologicalSpace F]

def overSide (U : Set F) : Set (TopCat.of (X × F)) := Prod.snd ⁻¹' U

def sideProjection (U : Set F) : TopCat.of (overSide X U) ⟶ X :=
  TopCat.ofHom ⟨fun z => z.val.1, continuous_subtypeVal.fst⟩

theorem side_contraction (U : Set F) [ContractibleSpace U] (p : F) (hp : p ∈ U) (n : ℕ) :
    inducedQ (inclusionQ _ (overSide X U)) n =
      inducedQ (sideProjection X U ≫ atLevel X p) n := by
  let f : C(overSide X U,U) :=
    ⟨fun z => ⟨z.val.2,z.property⟩,continuous_subtypeVal.snd.subtype_mk _⟩
  let g := ContinuousMap.const (overSide X U) (⟨p,hp⟩ : U)
  let i : C(U,F) := ⟨Subtype.val,continuous_subtypeVal⟩
  have h := (ContinuousMap.Homotopic.refl i).comp (maps_to_contractible f g)
  exact inducedQ_homotopic _ _ ((ContinuousMap.Homotopic.refl (sideProjection X U).hom).prodMk h) n

theorem change_level (U : Set F) [ContractibleSpace U] {p q : F}
    (hp : p ∈ U) (hq : q ∈ U) (n : ℕ) : inducedQ (atLevel X p) n = inducedQ (atLevel X q) n := by
  let i : C(U,F) := ⟨Subtype.val,continuous_subtypeVal⟩
  have h := (ContinuousMap.Homotopic.refl i).comp (maps_to_contractible
    (ContinuousMap.const X (⟨p,hp⟩ : U)) (ContinuousMap.const X (⟨q,hq⟩ : U)))
  exact inducedQ_homotopic _ _ ((ContinuousMap.Homotopic.refl (ContinuousMap.id X)).prodMk h) n

end KingWalterExperiment
