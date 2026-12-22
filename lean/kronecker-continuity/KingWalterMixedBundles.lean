import KingWalterUniversalFrames
import KingWalterProductChart
import KingWalterHomBundles
import KingWalterRange

/-! Extend the bundles of the two-term complex in the first factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum
open scoped Topology Matrix
variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

abbrev vertexProduct (n : ℕ) :=
  GrassmannFamily actualGeometry (fun v => n * D.dimension v) D.dimension

abbrev vertexPivots (n : ℕ) := PivotFamily (fun v => n * D.dimension v) D.dimension

abbrev vertexChart {n : ℕ} (I : vertexPivots D n) : Set (vertexProduct D n) :=
  familyChart actualGeometry I

variable {n : ℕ}

def vertexTransition (I J : vertexPivots D n) (x : vertexProduct D n) : BasisChanges D :=
  fun v => universalChange actualGeometry (I v) (J v) (x v)

theorem vertexTransition_self (I : vertexPivots D n) (x : vertexProduct D n)
    (hx : x ∈ vertexChart D I) : vertexTransition D I I x = 1 :=
  funext fun v => universalChange_self actualGeometry (I v) (x v) (hx v)

theorem vertexTransition_comp (I J K : vertexPivots D n) (x : vertexProduct D n)
    (hi : x ∈ vertexChart D I) (hj : x ∈ vertexChart D J) (hk : x ∈ vertexChart D K) :
    vertexTransition D I K x = vertexTransition D J K x * vertexTransition D I J x :=
  funext fun v => universalChange_comp actualGeometry (I v) (J v) (K v) (x v) (hi v) (hj v) (hk v)

theorem vertexTransition_continuous (I J : vertexPivots D n) (v : D.V) :
    ContinuousOn (fun x => (vertexTransition D I J x v).val) (vertexChart D I ∩ vertexChart D J) :=
  (universalChange_continuous actualGeometry (I v) (J v)).comp (continuous_apply v).continuousOn
    (fun _ hx => ⟨hx.1 v,hx.2 v⟩)

def mixedDomain (i : vertexPivots D n × Y) : Set (vertexProduct D n × Y) :=
  vertexChart D i.1 ×ˢ sectionDomain D hz P i.2

variable {α : D.V → ℤ} (hα : degree D α = 1)

def mixedBundle (r : ℕ) {ι : Type} [Fintype ι] (s t : ι → D.V) :
    VectorBundleCore ℂ (vertexProduct D r × Y) (Blocks D s t) (vertexPivots D r × Y) where
  baseSet := mixedDomain D hz P
  isOpen_baseSet i := (familyChart_open actualGeometry i.1).prod (sectionDomain_spec D hz P i.2).1
  indexAt x := ⟨Classical.choose (familyChart_cover actualGeometry x.1),x.2⟩
  mem_baseSet_at x := ⟨Classical.choose_spec (familyChart_cover actualGeometry x.1),
    (sectionDomain_spec D hz P x.2).2.1⟩
  coordChange i j x := blockChange D s t
    (vertexTransition D j.1 i.1 x.1) (transition D hz P hα i.2 j.2 x.2)
  coordChange_self := by
    intro i x hx f
    rw [vertexTransition_self D i.1 x.1 hx.1, transition_identity D hz P hα i.2 x.2 hx.2]
    exact blockChange_identity D s t f
  continuousOn_coordChange := by
    intro i j
    rw [continuousOn_iff_continuous_domRestrict]
    let U := mixedDomain D hz P i ∩ mixedDomain D hz P j
    refine blockChange_continuous D s t
      (fun x : U => vertexTransition D j.1 i.1 x.val.1)
      (fun x : U => transition D hz P hα i.2 j.2 x.val.2) ?_ ?_
    · intro v
      let p : U → (vertexChart D j.1 ∩ vertexChart D i.1 : Set _) :=
        fun x => ⟨x.val.1, x.property.2.1, x.property.1.1⟩
      have hp : Continuous p := continuous_subtypeVal.fst.subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mp
        (vertexTransition_continuous D j.1 i.1 v)).comp hp
    · intro v
      let p : U → overlap D hz P i.2 j.2 :=
        fun x => ⟨x.val.2, x.property.1.2, x.property.2.2⟩
      have hp : Continuous p := continuous_subtypeVal.snd.subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mp
        (transition_continuous D hz P hα i.2 j.2 v)).comp hp
  coordChange_comp := by
    intro i j k x hx f
    rw [blockChange_comp, vertexTransition_comp D k.1 j.1 i.1 x.1 hx.2.1 hx.1.2.1 hx.1.1.1,
      transition_comp D hz P hα i.2 j.2 k.2 x.2 hx.1.1.2 hx.1.2.2 hx.2.2]

end KingWalterExperiment
