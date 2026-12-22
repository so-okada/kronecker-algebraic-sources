import KingWalterAmbientOperator
import KingWalterLineTwist

/-! A continuous section of the dual tautological twist of the extended
target. Each fixed first point has precisely one zero in the product
of the quotient with a single projective space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)

def incidenceMatrix (p : Y × Y) : VertexSpace D →ₗ[ℂ] ArrowCoords D :=
  matrixComplex D ((fiberRepresentative D hz P p.1).val,(fiberRepresentative D hz P p.2).val)

variable {H K Z : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [TopologicalSpace Z]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}
  {k : Y × Y → ArrowCoords D →ₗ[ℂ] K} {s : Y × Y → K →ₗ[ℂ] ArrowCoords D}

def incidenceSection (j : Y × Y → VertexSpace D →ₗ[ℂ] H)
    (r : Y × Y → H →ₗ[ℂ] VertexSpace D) (k : Y × Y → ArrowCoords D →ₗ[ℂ] K)
    (p : (Y × Y) × Projectivization ℂ H) : H →L[ℂ] K × H :=
  lineRestriction (ambientOperator j r k (incidenceMatrix D hz P) p.1) p.2

def singleZeroSection (q : Y × Y → Z)
    (Q : Z × Projectivization ℂ H → (H →L[ℂ] K × H) →ₗ[ℂ] (H →L[ℂ] K × H))
    (σ : (Y × Y) × Projectivization ℂ H → H →L[ℂ] K × H) : Prop :=
  projectionFamily Q ∧ Continuous σ ∧ (∀ p, Q (q p.1,p.2) (σ p) = σ p) ∧
    ∀ x : Y, ∃! p : Y × Projectivization ℂ H, σ ((x,p.1),p.2) = 0

theorem incidenceSection_spec
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s) :
    singleZeroSection q (lineTwist (sumProjection R S)) (incidenceSection D hz P j r k) := by
  let d := incidenceMatrix D hz P
  have hd : Continuous fun u : (vertexHomBundle D hz P hα).TotalSpace =>
      (⟨u.1,d u.1 u.2⟩ : (arrowHomBundle D hz P hα).TotalSpace) :=
    totalDifferential_continuous D hz P hα
  refine ⟨lineTwist_family _ (sumProjection_family ha.1 hb.1),
    lineRestriction_continuous _ (ambientOperator_continuous ha hb d hd),
    fun p => lineRestriction_fixed _ _ _ (ambientOperator_fixed ha hb d p.1) p.2,?_⟩
  intro x
  let T := fun y => ↥(LinearMap.ker ((j (x,y)).comp (r (x,y))))
  let b : ∀ y, H ≃ₗ[ℂ] VertexSpace D × T y :=
    fun y => splitCoordinates (j (x,y)) (r (x,y)) (ha.2.2.2.1 (x,y))
  have h (p : Y × Projectivization ℂ H) :
      incidenceSection D hz P j r k ((x,p.1),p.2) = 0 ↔
      incidenceEvaluation D hz P x p.1 (b p.1) p.2.rep = 0 :=
    (lineRestriction_zero_iff (ambientOperator j r k d (x,p.1)) p.2).trans
      (ambientOperator_zero_iff ha hb d (x,p.1) p.2.rep)
  obtain ⟨p,hp,hu⟩ := projective_incidence_unique D hz P (T := T) x b
  exact ⟨p,(h p).mpr hp,fun z hz' => hu z ((h z).mp hz')⟩

theorem global_incidence [T2Space Y] (ha : Acyclic D) (hb : Balanced D) (hi : Indivisible D) :
    ∃ β : D.V → ℤ, ∃ hβ : degree D β = 1, ∃ b : ℕ, ∃ g : Y ⟶ vertexBase D b,
      evenDual (vertexBase D b) = ⊤ ∧
      ∃ n m : ℕ,
      let U := Fin n → VertexSpace D
      let W := Fin m → ArrowCoords D
      let B := vertexProduct D b × Y
      ∃ R : B → U →ₗ[ℂ] U, ∃ S : B → W →ₗ[ℂ] W,
      ∃ j : Y × Y → VertexSpace D →ₗ[ℂ] U, ∃ r : Y × Y → U →ₗ[ℂ] VertexSpace D,
      ∃ k : Y × Y → ArrowCoords D →ₗ[ℂ] W, ∃ s : Y × Y → W →ₗ[ℂ] ArrowCoords D,
        realizesCore (fun p => (g p.1,p.2)) (vertexHomBundle D hz P hβ) R j r ∧
        realizesCore (fun p => (g p.1,p.2)) (arrowHomBundle D hz P hβ) S k s ∧
        uniformImage (VertexSpace D) R ∧ uniformImage (ArrowCoords D) S ∧
        singleZeroSection (fun p => (g p.1,p.2)) (lineTwist (sumProjection R S))
          (incidenceSection D hz P j r k) := by
  obtain ⟨β,hβ⟩ := degree_one D hz hb hi
  obtain ⟨b,g,he,hv,hw⟩ := mixed_model D P ha hb hi hβ hz
  let : CompactSpace Y := presentation_compact D ha hb hi P
  let : CompactSpace (vertexProduct D b) := vertexProduct_compact D b
  let : T2Space (vertexProduct D b) := vertexProduct_separated D b
  let f : Y × Y → vertexProduct D b × Y := fun p => (g p.1,p.2)
  have hf : Continuous f := (g.hom.continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨n,R,j,r,hj,hR⟩ := projected_core f hf (vertexHomBundle D hz P hβ)
    (mixedBundle D hz P hβ b id id) hv
  obtain ⟨m,S,k,s,hk,hS⟩ := projected_core f hf (arrowHomBundle D hz P hβ)
    (mixedBundle D hz P hβ b D.source D.target) hw
  exact ⟨β,hβ,b,g,he,n,m,R,S,j,r,k,s,hj,hk,hR,hS,incidenceSection_spec D hz P hβ hj hk⟩

end KingWalterExperiment
