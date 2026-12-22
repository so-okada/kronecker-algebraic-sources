import KingWalterMixedBundles
import KingWalterFrameColumns

/-! The two systems of vertex transitions agree by a continuous change of frames. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum
open scoped Topology Matrix
variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

variable {α : D.V → ℤ} (hα : degree D α = 1) {n : ℕ}
  (c : Fin n → Y) (f : Fin n → C(Y,ℝ)) (hf : SupportsFrames D hz P c f)


def vertexMap (x : Y) : vertexProduct D n :=
  fun v => classifyingPoint D hz P hα c f hf actualGeometry v x

theorem vertexMap_continuous : Continuous (vertexMap D hz P hα c f hf) :=
  continuous_pi fun v => classifyingPoint_continuous D hz P hα c f hf actualGeometry v

def commonChart (i : Y) (I : vertexPivots D n) : Set Y :=
  sectionDomain D hz P i ∩ vertexMap D hz P hα c f hf ⁻¹' vertexChart D I

theorem commonChart_open (i : Y) (I : vertexPivots D n) :
    IsOpen (commonChart D hz P hα c f hf i I) :=
  (sectionDomain_spec D hz P i).1.inter ((familyChart_open actualGeometry I).preimage
    (vertexMap_continuous D hz P hα c f hf))

theorem commonChart_cover (x : Y) :
    ∃ I, x ∈ commonChart D hz P hα c f hf x I := by
  obtain ⟨I,hI⟩ := familyChart_cover actualGeometry (vertexMap D hz P hα c f hf x)
  exact ⟨I,(sectionDomain_spec D hz P x).2.1,hI⟩

def comparisonGauge (i : Y) (I : vertexPivots D n)
    (x : commonChart D hz P hα c f hf i I) : BasisChanges D :=
  fun v =>
    (show IsUnit (pivotMinor (I v) (localFrame D hz P hα c f hf v i x.val).val) from
      (minor_coordinates actualGeometry (I v)
        ⟨vertexMap D hz P hα c f hf x.val v,x.property.2 v⟩ _
        (classifyingPoint_eq D hz P hα c f hf actualGeometry v i x.val x.property.1).symm).1).unit

theorem comparisonGauge_continuous (i : Y) (I : vertexPivots D n) (v : D.V) :
    Continuous (fun x => (comparisonGauge D hz P hα c f hf i I x v).val) := by
  let p : commonChart D hz P hα c f hf i I → sectionDomain D hz P i :=
    fun x => ⟨x.val,x.property.1⟩
  have hp : Continuous p := continuous_subtypeVal.subtype_mk _
  have h := continuousOn_iff_continuous_domRestrict.mp
    (localFrame_continuous D hz P hα c f hf v i)
  exact (pivotMinor_continuous (I v)).comp (continuous_subtypeVal.comp (h.comp hp))

theorem comparisonGauge_apply (i : Y) (I : vertexPivots D n)
    (x : commonChart D hz P hα c f hf i I) (v : D.V) (l : Fin (n * D.dimension v)) :
    (comparisonGauge D hz P hα c f hf i I x v).val *ᵥ
      (universalFrame actualGeometry (I v)
        ⟨vertexMap D hz P hα c f hf x.val v,x.property.2 v⟩).val l =
    (localFrame D hz P hα c f hf v i x.val).val l :=
  (minor_coordinates actualGeometry (I v)
    ⟨vertexMap D hz P hα c f hf x.val v,x.property.2 v⟩ _
    (classifyingPoint_eq D hz P hα c f hf actualGeometry v i x.val x.property.1).symm).2 l

theorem comparisonGauge_change (i j : Y) (I J : vertexPivots D n) (x : Y)
    (hi : x ∈ commonChart D hz P hα c f hf i I) (hj : x ∈ commonChart D hz P hα c f hf j J) :
    transition D hz P hα i j x * comparisonGauge D hz P hα c f hf i I ⟨x,hi⟩ =
      comparisonGauge D hz P hα c f hf j J ⟨x,hj⟩ *
        vertexTransition D I J (vertexMap D hz P hα c f hf x) := by
  funext v
  apply Units.ext
  apply determined_by_columns (universalFrame actualGeometry (I v)
    ⟨vertexMap D hz P hα c f hf x v,hi.2 v⟩)
  intro l
  simp only [Pi.mul_apply, Units.val_mul, ← Matrix.mulVec_mulVec]
  rw [comparisonGauge_apply D hz P hα c f hf i I ⟨x,hi⟩ v l,
    localFrame_change D hz P hα c f hf v i j x hi.1 hj.1,vertexTransition,
    universalChange_apply actualGeometry (I v) (J v) _ (hi.2 v) (hj.2 v)]
  exact (comparisonGauge_apply D hz P hα c f hf j J ⟨x,hj⟩ v l).symm

end KingWalterExperiment
