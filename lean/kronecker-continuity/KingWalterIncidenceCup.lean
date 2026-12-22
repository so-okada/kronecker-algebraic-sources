import KingWalterBundleIncidence
import KingWalterPoleHomotopy
import KingWalterLiftCup

/-! The difference of the pole pullbacks on the actual extended
bundle gives classes with graph support and the diagonal cup identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology

abbrev incidenceSpace (Y : TopCat.{0}) (T : Type) [TopologicalSpace T] :=
  TopCat.of ((Y × Y) × T)

def forgetParameter (Y : TopCat.{0}) (T : Type) [TopologicalSpace T] :
    incidenceSpace Y T ⟶ squareSpace Y := TopCat.ofHom ⟨Prod.fst,continuous_fst⟩

def incidenceClassifier {Y B : TopCat.{0}} (g : Y ⟶ B) (T : Type) [TopologicalSpace T] :
    incidenceSpace Y T ⟶ TopCat.of ((B × Y) × T) :=
  TopCat.ofHom ⟨fun p => ((g p.1.1,p.1.2),p.2),
    ((g.hom.continuous.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd⟩

def offGraph {Y : TopCat.{0}} {T : Type} [TopologicalSpace T] (u : C(Y,T)) :
    Set (incidenceSpace Y T) := {p | ¬ (p.1.2 = p.1.1 ∧ p.2 = u p.1.1)}

theorem incidence_cup (D : Datum) (ha : Acyclic D) (hz : Nonzero D) (hb : Balanced D)
    (hi : Indivisible D) (hd : 0 < modelDimension D) :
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
      ∀ c : TotalDual (poleSpace A),
        let δ := pullDual (incidenceClassifier g T) (poleDifference A c)
        pullDual (inclusionQ _ (offGraph u)) δ = 0 ∧
        ∀ a, singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ firstMap Y) a) =
          singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ secondMap Y) a) := by
  intro Y P
  let : T2Space Y :=
    KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
  obtain ⟨b,g,he,n,R,hr,hm,A,σ,u,hc,hz',hl⟩ := bundle_incidence D hz P ha hb hi hd
  let T := Projectivization ℂ (Fin n → VertexSpace D)
  refine ⟨b,g,he,n,R,hr,hm,A,σ,u,hc,hz',hl,?_⟩
  intro c δ
  constructor
  · apply poleDifference_support A (incidenceClassifier g T) σ hc
    intro p hp h
    exact hp ((hz' _ _ _).mp h)
  · apply lifted_diagonal_cup D ha hz hb hi (forgetParameter Y T) δ
    apply poleDifference_support A (incidenceClassifier g T) σ hc
    intro p hp h
    exact hp ((hz' _ _ _).mp h).1.symm

end KingWalterExperiment
