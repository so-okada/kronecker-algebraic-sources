import KingWalterZeroGraph
import KingWalterBundleLink
import KingWalterBundleTwist

/-! The extended vector bundle, its continuous section along the classifier,
the exact graph of zeros and the local unit pairing, simultaneously for
all fixed first points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology
open Module

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)
  {Z H K : Type} [TopologicalSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}
  {k : Y × Y → ArrowCoords D →ₗ[ℂ] K} {s : Y × Y → K →ₗ[ℂ] ArrowCoords D}

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem bundle_incidence_of_frames [CompactSpace Y] [T2Space Y]
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s)
    (hr : uniformImage (VertexSpace D) R) (hs : uniformImage (ArrowCoords D) S)
    (hq : Continuous q) (hd : 0 < modelDimension D) :
    let B := Z × Projectivization ℂ H
    let E := StableModel (VertexSpace D) (ArrowCoords D) H
    ∃ A : VectorBundleCore ℂ B E B,
    ∃ σ : (Y × Y) × Projectivization ℂ H → E,
    ∃ u : C(Y,Projectivization ℂ H),
      Continuous (fun p : (Y × Y) × Projectivization ℂ H => (⟨(q p.1,p.2),σ p⟩ : A.TotalSpace)) ∧
      (∀ x y L, σ ((x,y),L) = 0 ↔ y = x ∧ L = u x) ∧
      ∀ x : Y, ∃ M : Representatives D, ∃ F : ArrowCoords D →L[ℂ] VertexSpace D,
        P.project M = x ∧ IsSplitting D M F ∧
        bundleUnitLink (ColumnModel D M F (LinearMap.ker (R (q (x,x))))) A
          (fun p : Y × Projectivization ℂ H => (q (x,p.1),p.2))
          (fun p => σ ((x,p.1),p.2)) (x,u x) := by
  obtain ⟨A,J,L,hA⟩ := extended_target_bundle ha.1 hb.1 hr hs
  obtain ⟨u,hu⟩ := incidence_zero_graph D hz P hα ha hb
  obtain ⟨_,hc,hf,_⟩ := incidenceSection_spec D hz P hα ha hb
  let v := incidenceSection D hz P j r k
  let Q := fun p : (Y × Y) × Projectivization ℂ H => (q p.1,p.2)
  have hQ : Continuous Q := (hq.comp continuous_fst).prodMk continuous_snd
  let σ := fun p => L (Q p) (v p)
  refine ⟨A,σ,u,hA.2.2.1.comp (hQ.prodMk hc),?_,?_⟩
  · intro x y l
    exact (recovered_zero hA _ _ (hf ((x,y),l))).trans (hu x y l)
  · intro x
    obtain ⟨M,F,hm,hsplit,l,hl⟩ := incidence_unit_link D hz P hα ha hb hq hd x
    have he : l = u x := ((hu x x l).mp hl.1).2
    subst l
    let f := fun p : Y × Projectivization ℂ H => (q (x,p.1),p.2)
    have h : Continuous f := (hq.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
    exact ⟨M,F,hm,hsplit,recover_unit_link hA f h (fun p => v ((x,p.1),p.2)) (x,u x) hl⟩

include hz in
theorem bundle_incidence [T2Space Y] (ha : Acyclic D) (hb : Balanced D) (hi : Indivisible D)
    (hd : 0 < modelDimension D) :
    ∃ b : ℕ, ∃ g : Y ⟶ vertexBase D b, evenDual (vertexBase D b) = ⊤ ∧
    ∃ n : ℕ,
    let H := Fin n → VertexSpace D
    let Z := vertexProduct D b × Y
    let B := Z × Projectivization ℂ H
    let E := StableModel (VertexSpace D) (ArrowCoords D) H
    ∃ R : Z → H →ₗ[ℂ] H, projectionFamily R ∧ uniformImage (VertexSpace D) R ∧
    ∃ A : VectorBundleCore ℂ B E B,
    ∃ σ : (Y × Y) × Projectivization ℂ H → E,
    ∃ u : C(Y,Projectivization ℂ H),
      Continuous (fun p : (Y × Y) × Projectivization ℂ H =>
        (⟨((g p.1.1,p.1.2),p.2),σ p⟩ : A.TotalSpace)) ∧
      (∀ x y L, σ ((x,y),L) = 0 ↔ y = x ∧ L = u x) ∧
      ∀ x : Y, ∃ M : Representatives D, ∃ F : ArrowCoords D →L[ℂ] VertexSpace D,
        P.project M = x ∧ IsSplitting D M F ∧
        bundleUnitLink (ColumnModel D M F (LinearMap.ker (R (g x,x)))) A
          (fun p : Y × Projectivization ℂ H => ((g x,p.1),p.2))
          (fun p => σ ((x,p.1),p.2)) (x,u x) := by
  let : CompactSpace Y := presentation_compact D ha hb hi P
  obtain ⟨β,hβ,b,g,he,n,m,R,S,j,r,k,s,hj,hk,hR,hS,_⟩ := global_incidence D hz P ha hb hi
  have hg : Continuous (fun p : Y × Y => ((g p.1,p.2) : vertexProduct D b × Y)) :=
    (g.hom.continuous.comp continuous_fst).prodMk continuous_snd
  exact ⟨b,g,he,n,R,hj.1,hR,bundle_incidence_of_frames D hz P hβ hj hk hR hS hg hd⟩

end KingWalterExperiment
