import KingWalterIncidenceCup
import KingWalterIncidenceRank
import KingWalterProjectiveCompact
import KingWalterSuspendedClass

/-! The canonical incidence bundle has a global rational class
normalized on every suspended fiber. Its north pullback extends across
the first factor and satisfies the diagonal multiplication identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology
open Module

theorem incidence_class (D : Datum) (ha : Acyclic D) (hz : Nonzero D) (hb : Balanced D)
    (hi : Indivisible D) (hd : 0 < modelDimension D) (hne : Nonempty (canonical D)) :
    let Y := canonical D
    let P := KroneckerScopedCanonicalGeometry.canonicalPresentation D
    ∃ b : ℕ, ∃ g : Y ⟶ vertexBase D b, evenDual (vertexBase D b) = ⊤ ∧
    ∃ n : ℕ,
    let H := Fin n → VertexSpace D
    let T := Projectivization ℂ H
    let Z := vertexProduct D b × Y
    let E := StableModel (VertexSpace D) (ArrowCoords D) H
    ∃ R : Z → H →ₗ[ℂ] H, projectionFamily R ∧ uniformImage (VertexSpace D) R ∧
    ∃ A : VectorBundleCore ℂ (Z × T) E (Z × T),
    ∃ σ : (Y × Y) × T → E, ∃ u : C(Y,T),
      Continuous (fun p : (Y × Y) × T => (⟨((g p.1.1,p.1.2),p.2),σ p⟩ : A.TotalSpace)) ∧
      (∀ x y L, σ ((x,y),L) = 0 ↔ y = x ∧ L = u x) ∧
      (∀ x : Y, ∃ M : Representatives D, ∃ F : ArrowCoords D →L[ℂ] VertexSpace D,
        P.project M = x ∧ IsSplitting D M F ∧
        bundleUnitLink (ColumnModel D M F (LinearMap.ker (R (g x,x)))) A
          (fun p : Y × T => ((g x,p.1),p.2))
          (fun p => σ ((x,p.1),p.2)) (x,u x)) ∧
      let d := finrank ℝ E
      let L := Homology (TopCat.of (suspendedFiber E)) d
      d = 2 * (modelDimension D + (finrank ℂ H - 1)) ∧
      ∃ c : TotalDual (poleSpace A), ∃ μ : Dual ℚ L, ∃ z : L,
        μ z = 1 ∧ finrank ℚ (Dual ℚ L) = 1 ∧
        (∀ l, l ≠ d → c l = 0) ∧
        (∀ x w, c d (inducedQ (poleAt A x) d w) = μ w) ∧
        pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) c = 0 ∧
        let δ := pullDual (incidenceClassifier g T) (pullDual (poleMap A 1 one_ne_zero) c)
        pullDual (inclusionQ _ (offGraph u)) δ = 0 ∧
        ∀ a, singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ firstMap Y) a) =
          singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ secondMap Y) a) := by
  intro Y P
  obtain ⟨b,g,he,n,R,hr,hm,A,σ,u,hc,hz',hl,hcup⟩ := incidence_cup D ha hz hb hi hd
  let H := Fin n → VertexSpace D
  let E := StableModel (VertexSpace D) (ArrowCoords D) H
  let : CompactSpace (canonical D) := canonical_compact D ha hb hi
  let : CompactSpace (vertexProduct D b) := vertexProduct_compact D b
  let : CompactSpace (Projectivization ℂ H) := projective_compact H
  obtain ⟨x⟩ := hne
  obtain ⟨M,F,_,hF,_⟩ := hl x
  have heq := incidence_real_rank D hz M F hF hm (g x,x)
  have hp : 0 < finrank ℝ E := by rw [heq]; omega
  obtain ⟨c,μ,z,hmz,h₁,hdeg,hfib,hs⟩ := suspended_class A hp
  refine ⟨b,g,he,n,R,hr,hm,A,σ,u,hc,hz',hl,heq,c,μ,z,hmz,h₁,hdeg,hfib,hs,?_⟩
  have h := hcup c
  have hδ : poleDifference A c = pullDual (poleMap A 1 one_ne_zero) c := by
    rw [poleDifference,LinearMap.sub_apply,hs,sub_zero]
  rw [hδ] at h
  exact h

end KingWalterExperiment
