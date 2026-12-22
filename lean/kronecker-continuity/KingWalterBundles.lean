import KingWalterSection
import Mathlib.Topology.VectorBundle.Basic

/-!
The vertex bundles and arrow matrices on the actual quotient. The chart functions
are the local representatives, and the transition functions are the unique
isomorphisms whose determinant character is one.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

def sectionDomain (i : Y) : Set Y := Classical.choose (local_representative D hz P i)

theorem sectionDomain_spec (i : Y) :
    IsOpen (sectionDomain D hz P i) ∧ i ∈ sectionDomain D hz P i ∧
    ∃ s : sectionDomain D hz P i → Representatives D,
      Continuous s ∧ ∀ u, P.project (s u) = u.val :=
  Classical.choose_spec (local_representative D hz P i)

def localRep (i : Y) : sectionDomain D hz P i → Representatives D :=
  Classical.choose (sectionDomain_spec D hz P i).2.2

theorem localRep_spec (i : Y) :
    Continuous (localRep D hz P i) ∧ ∀ u, P.project (localRep D hz P i u) = u.val :=
  Classical.choose_spec (sectionDomain_spec D hz P i).2.2

abbrev overlap (i j : Y) := sectionDomain D hz P i ∩ sectionDomain D hz P j

def matchOn (i j : Y) (x : overlap D hz P i j) : Matched D :=
  ⟨(localRep D hz P i ⟨x.val, x.property.1⟩, localRep D hz P j ⟨x.val, x.property.2⟩),
    (P.fibers (localRep D hz P i ⟨x.val, x.property.1⟩)
      (localRep D hz P j ⟨x.val, x.property.2⟩)).mp
        (((localRep_spec D hz P i).2 ⟨x.val, x.property.1⟩).trans
          ((localRep_spec D hz P j).2 ⟨x.val, x.property.2⟩).symm)⟩

theorem matchOn_continuous (i j : Y) : Continuous (matchOn D hz P i j) := by
  have h1 : Continuous (fun x : overlap D hz P i j =>
      (⟨x.val, x.property.1⟩ : sectionDomain D hz P i)) := continuous_subtypeVal.subtype_mk _
  have h2 : Continuous (fun x : overlap D hz P i j =>
      (⟨x.val, x.property.2⟩ : sectionDomain D hz P j)) := continuous_subtypeVal.subtype_mk _
  exact (((localRep_spec D hz P i).1.comp h1).prodMk
    ((localRep_spec D hz P j).1.comp h2)).subtype_mk _

variable {α : D.V → ℤ} (hα : degree D α = 1)

def transition (i j x : Y) : BasisChanges D := by
  classical
  exact if h : x ∈ overlap D hz P i j then
    transportGauge D hz hα (matchOn D hz P i j ⟨x, h⟩) else 1

theorem transition_eq (i j : Y) {x : Y} (hx : x ∈ overlap D hz P i j) :
    transition D hz P hα i j x = transportGauge D hz hα (matchOn D hz P i j ⟨x, hx⟩) :=
  dite_eq_left hx

theorem transition_continuous (i j : Y) (v : D.V) :
    ContinuousOn (fun x => (transition D hz P hα i j x v).val) (overlap D hz P i j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((transportGauge_continuous D hz hα v).comp (matchOn_continuous D hz P i j)).congr
  intro x
  exact congrArg (fun g : BasisChanges D => (g v).val) (transition_eq D hz P hα i j x.property).symm

theorem transition_comp (i j k x : Y) (hi : x ∈ sectionDomain D hz P i)
    (hj : x ∈ sectionDomain D hz P j) (hk : x ∈ sectionDomain D hz P k) :
    transition D hz P hα i k x =
      transition D hz P hα j k x * transition D hz P hα i j x := by
  rw [transition_eq D hz P hα i k ⟨hi,hk⟩, transition_eq D hz P hα j k ⟨hj,hk⟩,
    transition_eq D hz P hα i j ⟨hi,hj⟩]
  exact transportGauge_comp D hz hα (localRep D hz P i ⟨x,hi⟩)
    (localRep D hz P j ⟨x,hj⟩) (localRep D hz P k ⟨x,hk⟩)
    (matchOn D hz P i j ⟨x,hi,hj⟩).property
    (matchOn D hz P j k ⟨x,hj,hk⟩).property

theorem transition_identity (i x : Y) (hi : x ∈ sectionDomain D hz P i) :
    transition D hz P hα i i x = 1 := by
  have h := transition_comp D hz P hα i i i x hi hi hi
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem transition_intertwines (i j x : Y) (hi : x ∈ sectionDomain D hz P i)
    (hj : x ∈ sectionDomain D hz P j) (a : D.A) :
    (transition D hz P hα i j x (D.target a)).val * (localRep D hz P i ⟨x,hi⟩).val a =
      (localRep D hz P j ⟨x,hj⟩).val a * (transition D hz P hα i j x (D.source a)).val := by
  rw [transition_eq D hz P hα i j ⟨hi,hj⟩]
  exact (gauge_eq_iff D.source D.target D.dimension _ _ _).mp
    (transportGauge_spec D hz hα (matchOn D hz P i j ⟨x,hi,hj⟩)).1 a

def vertexChange (i j : Y) (v : D.V) (x : Y) : Space (D.dimension v) →L[ℂ] Space (D.dimension v) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (transition D hz P hα i j x v).val)

theorem vertexChange_continuous (i j : Y) (v : D.V) :
    ContinuousOn (vertexChange D hz P hα i j v) (overlap D hz P i j) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_clm_apply]
  intro u
  have h := continuousOn_iff_continuous_domRestrict.mp (transition_continuous D hz P hα i j v)
  exact h.matrix_mulVec continuous_const

def vertexBundle (v : D.V) : VectorBundleCore ℂ Y (Space (D.dimension v)) Y where
  baseSet := sectionDomain D hz P
  isOpen_baseSet i := (sectionDomain_spec D hz P i).1
  indexAt := id
  mem_baseSet_at i := (sectionDomain_spec D hz P i).2.1
  coordChange i j := vertexChange D hz P hα i j v
  coordChange_self := by
    intro i x hi u
    change Matrix.toLin' (transition D hz P hα i i x v).val u = u
    rw [transition_identity D hz P hα i x hi, Pi.one_apply, Units.val_one, Matrix.toLin'_apply', Matrix.mulVecLin_one]
    rfl
  continuousOn_coordChange i j := vertexChange_continuous D hz P hα i j v
  coordChange_comp := by
    intro i j k x hx u
    change Matrix.toLin' (transition D hz P hα j k x v).val
      (Matrix.toLin' (transition D hz P hα i j x v).val u) =
      Matrix.toLin' (transition D hz P hα i k x v).val u
    simp only [transition_comp D hz P hα i j k x hx.1.1 hx.1.2 hx.2, Pi.mul_apply, Units.val_mul,
      Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply]

end KingWalterExperiment
