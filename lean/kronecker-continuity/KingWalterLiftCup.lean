import KingWalterFaceDescent

/-! Pull the diagonal neighborhood back along an arbitrary map,
including the projection that discards the projective parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace KingWalterExperiment
open CategoryTheory KroneckerScopedModuli KroneckerApplicationScope

def awayFromDiagonal {X Y : TopCat.{0}} (f : X ⟶ squareSpace Y) : Set X :=
  {p | (f p).1 ≠ (f p).2}

theorem lifted_diagonal_cup (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D) {X : TopCat.{0}}
    (f : X ⟶ squareSpace (canonical D)) (δ : TotalDual X)
    (hs : pullDual (inclusionQ X (awayFromDiagonal f)) δ = 0) (a : TotalDual (canonical D)) :
    singularCup X δ (pullDual (f ≫ firstMap (canonical D)) a) =
      singularCup X δ (pullDual (f ≫ secondMap (canonical D)) a) := by
  obtain ⟨V,hv,hd,he⟩ := canonical_neighborhood D ha hz hb hi
  let Y := canonical D
  let : T2Space Y :=
    KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
  let W : Set X := f ⁻¹' V
  have ho : IsOpen (awayFromDiagonal f) :=
    isOpen_ne_fun f.hom.continuous.fst f.hom.continuous.snd
  have hw : IsOpen W := hv.preimage f.hom.continuous
  have hu (x : X) : x ∈ awayFromDiagonal f ∨ x ∈ W := by
    by_cases h : (f x).1 = (f x).2
    · right
      change f x ∈ V
      have hmem := hd (f x).1
      rw [show ((f x).1,(f x).1) = f x from Prod.ext rfl h] at hmem
      exact hmem
    · exact Or.inl h
  let j : TopCat.of W ⟶ TopCat.of V := TopCat.ofHom
    ⟨fun p => ⟨f p.val,p.property⟩,(f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply vanishing_product X _ _ ho hw hu _ (singularCup_faces X) _ _ hs
  rw [map_sub, pullDual_comp f, pullDual_comp f, ← pullDual_comp (inclusionQ X W) f,
    ← pullDual_comp (inclusionQ X W) f,
    show inclusionQ X W ≫ f = j ≫ includeNeighborhood Y V from rfl,
    pullDual_comp j, pullDual_comp j]
  exact sub_eq_zero.mpr (congrArg (pullDual j) (he a))

end KingWalterExperiment
