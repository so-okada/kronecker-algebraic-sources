import KingWalterGlobalSection

/-! Use any continuous lifts of a pair of moduli points in the fixed local
domains. Construct compatible continuous frames for both terms of the complex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology
open KroneckerFiniteQuiverHom

variable (D : Datum)

def blockEquiv {I : Type} [Fintype I] (s t : I → D.V) (g h : BasisChanges D) :
    Blocks D s t ≃ₗ[ℂ] Blocks D s t where
  toLinearMap := (blockChange D s t g h).toLinearMap
  invFun := blockChange D s t g⁻¹ h⁻¹
  left_inv v := by
    change blockChange D s t g⁻¹ h⁻¹ (blockChange D s t g h v) = v
    rw [blockChange_comp,mul_inv_cancel,inv_mul_cancel,blockChange_identity]
  right_inv v := by
    change blockChange D s t g h (blockChange D s t g⁻¹ h⁻¹ v) = v
    rw [blockChange_comp,inv_mul_cancel,mul_inv_cancel,blockChange_identity]

variable {X V ι : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]

def coreFrame (A : VectorBundleCore ℂ X V ι) (i : ι) (x : X) (h : x ∈ A.baseSet i) :
    V ≃ₗ[ℂ] V where
  toLinearMap := (A.coordChange i (A.indexAt x) x).toLinearMap
  invFun := A.coordChange (A.indexAt x) i x
  left_inv v := by
    change A.coordChange (A.indexAt x) i x (A.coordChange i (A.indexAt x) x v) = v
    rw [A.coordChange_comp _ _ _ _ ⟨⟨h,A.mem_baseSet_at x⟩,h⟩,A.coordChange_self _ _ h]
  right_inv v := by
    change A.coordChange i (A.indexAt x) x (A.coordChange (A.indexAt x) i x v) = v
    rw [A.coordChange_comp _ _ _ _ ⟨⟨A.mem_baseSet_at x,h⟩,A.mem_baseSet_at x⟩,
      A.coordChange_self _ _ (A.mem_baseSet_at x)]

theorem coreFrame_continuous {Z : Type} [TopologicalSpace Z]
    (A : VectorBundleCore ℂ X V ι) (i : ι) (x : Z → X) (hx : Continuous x)
    (h : ∀ z, x z ∈ A.baseSet i) (v : Z → V) (hv : Continuous v) :
    Continuous fun z => (⟨x z,coreFrame A i (x z) (h z) (v z)⟩ : A.TotalSpace) :=
  (A.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
    (hx.prodMk hv) (fun z => (A.mem_localTriv_target i _).mpr (h z))

variable (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)

theorem representative_frames (p : X → Y × Y) (hp : Continuous p) (i : Y × Y)
    (hi : ∀ x, p x ∈ pairDomain D hz P i) (M N : X → Representatives D)
    (hm : Continuous M) (hn : Continuous N)
    (hM : ∀ x, P.project (M x) = (p x).1) (hN : ∀ x, P.project (N x) = (p x).2) :
    ∃ a : X → VertexSpace D ≃ₗ[ℂ] VertexSpace D, ∃ b : X → ArrowCoords D ≃ₗ[ℂ] ArrowCoords D,
      (∀ v, Continuous fun x => (⟨p x,a x v⟩ : (vertexHomBundle D hz P hα).TotalSpace)) ∧
      (∀ w, Continuous fun x => (⟨p x,b x w⟩ : (arrowHomBundle D hz P hα).TotalSpace)) ∧
      ∀ x v, incidenceMatrix D hz P (p x) (a x v) =
        b x (pairedComplex D (repCoords D (M x),repCoords D (N x)) v) := by
  let A := vertexHomBundle D hz P hα
  let B := arrowHomBundle D hz P hα
  let u : X → sectionDomain D hz P i.1 := fun x => ⟨(p x).1,(hi x).1⟩
  let v : X → sectionDomain D hz P i.2 := fun x => ⟨(p x).2,(hi x).2⟩
  let L := localRep D hz P i.1
  let R := localRep D hz P i.2
  let m : X → Matched D := fun x => ⟨(L (u x),M x),
    (P.fibers _ _).mp (((localRep_spec D hz P i.1).2 (u x)).trans (hM x).symm)⟩
  let n : X → Matched D := fun x => ⟨(N x,R (v x)),
    (P.fibers _ _).mp ((hN x).trans ((localRep_spec D hz P i.2).2 (v x)).symm)⟩
  have cm : Continuous m := (((localRep_spec D hz P i.1).1.comp
    (show Continuous u from hp.fst.subtype_mk _)).prodMk hm).subtype_mk _
  have cn : Continuous n := (hn.prodMk ((localRep_spec D hz P i.2).1.comp
    (show Continuous v from hp.snd.subtype_mk _))).subtype_mk _
  let g := fun x => transportGauge D hz hα (m x)
  let h := fun x => transportGauge D hz hα (n x)
  have hg (w : D.V) : Continuous fun x => (g x w).val :=
    (transportGauge_continuous D hz hα w).comp cm
  have hh (w : D.V) : Continuous fun x => (h x w).val :=
    (transportGauge_continuous D hz hα w).comp cn
  let a := fun x => (blockEquiv D id id (g x) (h x)).trans (coreFrame A i (p x) (hi x))
  let b := fun x => (blockEquiv D D.source D.target (g x) (h x)).trans
    (coreFrame B i (p x) (hi x))
  refine ⟨a,b,?_,?_,?_⟩
  · intro f
    exact coreFrame_continuous A i p hp hi _
      ((blockChange_continuous D id id g h hg hh).clm_apply (continuous_const (y := f)))
  · intro f
    exact coreFrame_continuous B i p hp hi _
      ((blockChange_continuous D D.source D.target g h hg hh).clm_apply (continuous_const (y := f)))
  · intro x f
    let z : A.TotalSpace := ⟨p x,a x f⟩
    have hc := congrArg Prod.snd (differential_chart D hz P hα i z (hi x))
    apply (coreFrame B i (p x) (hi x)).symm.injective
    change (coreFrame B i (p x) (hi x)).symm (incidenceMatrix D hz P (p x) (a x f)) =
      (coreFrame B i (p x) (hi x)).symm (coreFrame B i (p x) (hi x)
        (blockChange D D.source D.target (g x) (h x)
          (pairedComplex D (repCoords D (M x),repCoords D (N x)) f)))
    rw [LinearEquiv.symm_apply_apply]
    change (coreFrame B i (p x) (hi x)).symm (incidenceMatrix D hz P (p x) (a x f)) =
      pairedComplex D ((L (u x)).val,(R (v x)).val)
        ((coreFrame A i (p x) (hi x)).symm (coreFrame A i (p x) (hi x)
          (blockChange D id id (g x) (h x) f))) at hc
    rw [LinearEquiv.symm_apply_apply] at hc
    exact hc.trans (complex_natural D (M x).val (N x).val (L (u x)).val (R (v x)).val
      (g x) (h x)
      ((gauge_eq_iff D.source D.target D.dimension _ _ _).mp (transportGauge_spec D hz hα (m x)).1)
      ((gauge_eq_iff D.source D.target D.dimension _ _ _).mp (transportGauge_spec D hz hα (n x)).1)
      f).symm

end KingWalterExperiment
