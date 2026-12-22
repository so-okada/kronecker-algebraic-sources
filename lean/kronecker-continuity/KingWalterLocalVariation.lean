import KingWalterMVDifference
import KingWalterTransgression
import KingWalterFiberOverlap

/-! For a product chart around a zero, compute the variation on
a cycle by its local boundary and a suspended fiber functional. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ContractibleSpace B]

def fiberProjection (B : Type) [TopologicalSpace B] (F : Type) [TopologicalSpace F] :
    TopCat.of (B × F) ⟶ TopCat.of F := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

theorem contract_first (p : B) (F : Type) [TopologicalSpace F] (n : ℕ)
    (z : Homology (TopCat.of (B × F)) n) :
    inducedQ (atFiber (TopCat.of B) F p) n (inducedQ (fiberProjection B F) n z) = z := by
  let X := TopCat.of (B × F)
  let f : X ⟶ X := fiberProjection B F ≫ atFiber (TopCat.of B) F p
  have h : f.hom.Homotopic (ContinuousMap.id X) :=
    (maps_to_contractible (ContinuousMap.const X p) (toBase (TopCat.of B) F).hom).prodMk
      (ContinuousMap.Homotopic.refl (fiberProjection B F).hom)
  rw [inducedQ_comp,inducedQ_homotopic f (𝟙 X) h,inducedQ_id]

abbrev localSide (B E : Type) [TopologicalSpace B] [NormedAddCommGroup E] (a : ℝ) :=
  overSide (TopCat.of B) (polarSide E a)

abbrev localBand (B E : Type) [TopologicalSpace B] [NormedAddCommGroup E] :=
  (localSide B E 1 ∩ localSide B E (-1) : Set (TopCat.of (B × suspendedFiber E)))

def bandProjection (B E : Type) [TopologicalSpace B] [NormedAddCommGroup E] :
    TopCat.of (localBand B E) ⟶ TopCat.of (middleBand E) :=
  TopCat.ofHom ⟨fun p => ⟨p.val.2,p.property⟩,continuous_subtypeVal.snd.subtype_mk _⟩

theorem local_variation {X Z : TopCat.{0}} {U V : Set X}
    (f g : X ⟶ Z) (m : TopCat.of (B × suspendedFiber E) ⟶ Z)
    (a : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of (localBand B E))
    (b : TopCat.of U ⟶ TopCat.of (localSide B E 1))
    (c : TopCat.of U ⟶ TopCat.of (localSide B E (-1)))
    (hl : a ≫ overlapLeft _ (localSide B E 1) (localSide B E (-1)) = overlapLeft X U V ≫ b)
    (hr : a ≫ overlapRight _ (localSide B E 1) (localSide B E (-1)) = overlapLeft X U V ≫ c)
    (hf : inclusionQ X U ≫ f = b ≫ inclusionQ _ (localSide B E 1) ≫ m)
    (hg : inclusionQ X U ≫ g = c ≫ inclusionQ _ (localSide B E (-1)) ≫ m)
    (hv : inclusionQ X V ≫ f = inclusionQ X V ≫ g)
    (ho : IsOpen U) (hp : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    (p : B) (n : ℕ) (d : Dual ℚ (Homology Z (n+1)))
    (μ : Dual ℚ (Homology (TopCat.of (suspendedFiber E)) (n+1)))
    (he : ∀ z, d (inducedQ (atFiber (TopCat.of B) (suspendedFiber E) p ≫ m) (n+1) z) = μ z)
    (ν : Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n))
    (hν : ∀ z, ν (inducedQ (dropHeight E) n (suspensionBoundary E n z)) = μ z)
    (x : Homology X (n+1)) :
    d (inducedQ f (n+1) x) - d (inducedQ g (n+1) x) =
      ν (inducedQ (a ≫ bandProjection B E ≫ dropHeight E) n (mvBoundary X U V ho hp hc n x)) := by
  let Y := TopCat.of (B × suspendedFiber E)
  let S := localSide B E 1
  let T := localSide B E (-1)
  have hs : IsOpen S := (polarSide_open E 1).preimage continuous_snd
  have ht : IsOpen T := (polarSide_open E (-1)).preimage continuous_snd
  have hd (y : Y) : y ∈ S ∨ y ∈ T := polarSide_cover E y.2
  obtain ⟨y,hy,hb⟩ := mv_difference f g m a b c hl hr hf hg hv ho hp hc hs ht hd n x
  let π := fiberProjection B (suspendedFiber E)
  have h : Set.MapsTo π S (polarSide E 1) := fun _ h => h
  have k : Set.MapsTo π T (polarSide E (-1)) := fun _ h => h
  have hn : inducedQ (bandProjection B E) n (mvBoundary Y S T hs ht hd n y) =
      suspensionBoundary E n (inducedQ π (n+1) y) :=
    mv_naturality π h k hs ht hd (polarSide_open E 1) (polarSide_open E (-1))
      (polarSide_cover E) n y
  have hμ := he (inducedQ π (n+1) y)
  unfold π at hμ
  rw [← inducedQ_comp,contract_first] at hμ
  rw [← map_sub,← hy,hμ,← hν,← hn,hb,← inducedQ_comp a,← inducedQ_comp (bandProjection B E)]

end KingWalterExperiment
