import KingWalterLocalLink
import KingWalterProjectiveCompact

/-! Linking number one at each projective zero in positive moduli
dimension. The same generator and cycle are used on the inclusion and
section sides of the comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology
open Module KingDimcaExperiment Topology
open scoped ContinuousMap

def unitLink {B W : Type} [TopologicalSpace B] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (Q : B → W →ₗ[ℂ] W)
    (σ : B → W) (a : B) : Prop :=
  let n := finrank ℝ E - 1
  let L := Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n)
  σ a = 0 ∧ finrank ℚ L = 1 ∧
  ∃ d : ℝ, ∃ hd : 0 < d, ∃ b : Metric.ball (0 : E) d → B,
    IsOpenEmbedding b ∧ b ⟨0,Metric.mem_ball_self hd⟩ = a ∧
    ∃ t : Metric.ball (0 : E) d → E →ₗ[ℂ] W,
      (∀ v, Continuous fun z => t z v) ∧ (∀ z, fixedFrame (Q (b z)) (t z)) ∧
      ∃ i m : C(linkDomain E d,nonzeroVectors E),
        (∀ z, (i z).val = z.val) ∧
        (∀ z : linkDomain E d, σ (b ⟨z.val,z.property.1⟩) = t ⟨z.val,z.property.1⟩ (m z).val) ∧
        homologyMapQ (TopCat.ofHom m) n = homologyMapQ (TopCat.ofHom i) n ∧
        ∀ μ : L, μ ≠ 0 → ∃ z, μ (homologyMapQ (TopCat.ofHom i) n z) = 1 ∧
          μ (homologyMapQ (TopCat.ofHom m) n z) = 1

theorem chart_unit_link {A B W E K : Type} [TopologicalSpace A] [TopologicalSpace B]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    {Q : B → W →ₗ[ℂ] W} {σ : B → W} {a : A} {f : A → B} {g : A → E × K}
    {τ : A → (E × K) →ₗ[ℂ] W} (h : sectionChart Q σ a f g (incidenceNormal E K) τ)
    (hp : 0 < finrank ℂ E) : unitLink (E × K) Q σ (f a) := by
  obtain ⟨d,hd,b,ho,hb,t,hc,ht,i,m,hi,hm,hh⟩ := section_link_maps h
  have hr : 0 < finrank ℂ (E × K) := by rw [finrank_prod]; omega
  let n := finrank ℝ (E × K) - 1
  exact ⟨(sectionChart_zero h a).mpr rfl,link_dual_rank hr,d,hd,b,ho,hb,t,hc,ht,
    i,m,hi,hm,(hh n).1,link_unit_pairing i m n (hh n).1 (hh n).2⟩

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)
  {Z H K : Type} [TopologicalSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}
  {k : Y × Y → ArrowCoords D →ₗ[ℂ] K} {s : Y × Y → K →ₗ[ℂ] ArrowCoords D}

theorem incidence_unit_link [FiniteDimensional ℂ H]
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s) (hq : Continuous q)
    (hd : 0 < modelDimension D) (x : Y) :
    ∃ M : Representatives D, ∃ F : ArrowCoords D →L[ℂ] VertexSpace D,
      P.project M = x ∧ IsSplitting D M F ∧
      ∃ L : Projectivization ℂ H,
        unitLink (ColumnModel D M F (LinearMap.ker (R (q (x,x)))))
          (fun p : Y × Projectivization ℂ H => lineTwist (sumProjection R S) (q (x,p.1),p.2))
          (fun p => incidenceSection D hz P j r k ((x,p.1),p.2)) (x,L) := by
  obtain ⟨M,rfl⟩ := P.quotient.surjective x
  obtain ⟨F,hF⟩ := tangent_splitting D M.val
  obtain ⟨U,_,hx,f,g,t,hf,h⟩ := incidence_section_chart D hz P hα M F hF ha hb hq
  let a := (⟨P.project M,hx⟩ : U)
  have hp : 0 < finrank ℂ (SliceSpace D M.val F) := by
    rw [slice_dimension_eq D M F hF hz]
    exact hd
  refine ⟨M,F,rfl,hF,(f (a,0)).2,?_⟩
  have he : f (a,0) = (P.project M,(f (a,0)).2) := Prod.ext (hf _) rfl
  have hu := chart_unit_link h hp
  change unitLink _ _ _ (f (a,0)) at hu
  rw [he] at hu
  exact hu

end KingWalterExperiment
