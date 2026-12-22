import KingWalterPointIndex
import KingWalterIncidenceClass

/-! The extended class on the canonical quotient. On every slice
its evaluation is the Mayer–Vietoris boundary paired with a normalized
generator on the punctured chart of the unique zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8400000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology
open Module

def sliceInclusion (Y : TopCat.{0}) (T : Type) [TopologicalSpace T] (x : Y) :
    TopCat.of (Y × T) ⟶ incidenceSpace Y T :=
  TopCat.ofHom ⟨fun p => ((x,p.1),p.2),
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd⟩

theorem incidence_slices (D : Datum) (ha : Acyclic D) (hz : Nonzero D) (hb : Balanced D)
    (hi : Indivisible D) (hd : 0 < modelDimension D) (hne : Nonempty (canonical D)) :
    let Y := canonical D
    ∃ b : ℕ, ∃ g : Y ⟶ vertexBase D b, evenDual (vertexBase D b) = ⊤ ∧
    ∃ n : ℕ,
    let H := Fin n → VertexSpace D
    let T := Projectivization ℂ H
    let r := 2 * (modelDimension D + (finrank ℂ H - 1))
    ∃ u : C(Y,T), ∃ w : TotalDual (TopCat.of ((vertexProduct D b × Y) × T)),
      (∀ i, i ≠ r → w i = 0) ∧
      let δ := pullDual (incidenceClassifier g T) w
      pullDual (inclusionQ _ (offGraph u)) δ = 0 ∧
      (∀ a, singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ firstMap Y) a) =
        singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ secondMap Y) a)) ∧
      ∀ x : Y, pointIndex (TopCat.of (Y × T)) (x,u x) r (pullDual (sliceInclusion Y T x) δ) := by
  intro Y
  obtain ⟨b,g,he,n,R,_,_,A,σ,u,hc,hz',hl,hr,c,μ,z,hm,_,hdeg,hfib,hs,hout,hcup⟩ :=
    incidence_class D ha hz hb hi hd hne
  let H := Fin n → VertexSpace D
  let T := Projectivization ℂ H
  let E := StableModel (VertexSpace D) (ArrowCoords D) H
  let w := pullDual (poleMap A 1 one_ne_zero) c
  refine ⟨b,g,he,n,u,w,?_,hout,hcup,?_⟩
  · intro i hi'
    have hn : i ≠ finrank ℝ E := fun h => hi' (h.trans hr)
    apply LinearMap.ext
    intro y
    change c i (inducedQ (poleMap A 1 one_ne_zero) i y) = 0
    rw [hdeg i hn]
    rfl
  · intro x
    let : T2Space (canonical D) :=
      KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
    let : CompactSpace (canonical D) := canonical_compact D ha hb hi
    let : T2Space T := projective_separated H
    let : CompactSpace T := projective_compact H
    let j := sliceInclusion Y T x
    let q := j ≫ incidenceClassifier g T
    let s := fun p : Y × T => σ ((x,p.1),p.2)
    obtain ⟨M,F,_,_,hlink⟩ := hl x
    have hp : 0 < finrank ℝ E := by rw [hr]; omega
    have hzero (p : Y × T) (h : s p = 0) : p = (x,u x) := by
      obtain ⟨h₁,h₂⟩ := (hz' x p.1 p.2).mp h
      exact Prod.ext h₁ h₂
    have h := bundle_point_index A (X := TopCat.of (Y × T))
      (E := ColumnModel D M F (LinearMap.ker (R (g x,x)))) q s (x,u x)
      (hc.comp j.hom.continuous) hzero hlink hp c
      ⟨z,(hfib _ z).trans hm⟩ hs
    rw [hr] at h
    exact (congrArg (pointIndex (TopCat.of (Y × T)) (x,u x)
      (2 * (modelDimension D + (finrank ℂ H - 1))))
      (pullDual_comp j (incidenceClassifier g T) w)).mp h

end KingWalterExperiment
