import KingWalterMovingColumn
import KingWalterRepresentativeFrame
import KingWalterTwistedFrame

/-! Continuous frames on the arrow and kernel summands after the moving
straightening of the target. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)
  (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
  {X Z H K T : Type} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}
  {k : Y × Y → ArrowCoords D →ₗ[ℂ] K} {s : Y × Y → K →ₗ[ℂ] ArrowCoords D}

abbrev ColumnModel (T : Type) := SliceSpace D M.val F × OrbitSpace D M × T

theorem unit_operator_bijective (G : K →L[ℂ] K) (hG : IsUnit G) :
    Function.Bijective G := by
  obtain ⟨u,rfl⟩ := hG
  have hl : Function.LeftInverse (⇑(↑(u⁻¹) : K →L[ℂ] K)) (⇑(↑u : K →L[ℂ] K)) :=
    fun w => congrArg (fun L : K →L[ℂ] K => L w) u.inv_val
  have hr : Function.RightInverse (⇑(↑(u⁻¹) : K →L[ℂ] K)) (⇑(↑u : K →L[ℂ] K)) :=
    fun w => congrArg (fun L : K →L[ℂ] K => L w) u.val_inv
  exact ⟨hl.injective,hr.surjective⟩

def targetColumn (k : ArrowCoords D →ₗ[ℂ] K) (b : ArrowCoords D ≃ₗ[ℂ] ArrowCoords D)
    (G : ArrowCoords D →L[ℂ] ArrowCoords D) (l : T →ₗ[ℂ] H) :
    ColumnModel D M F T →ₗ[ℂ] K × H :=
  let w := (k.comp b.toLinearMap).comp (G.toLinearMap.comp (sumTarget D M F))
  (w.prodMap l).comp (LinearEquiv.prodAssoc ℂ (SliceSpace D M.val F) (OrbitSpace D M) T).symm.toLinearMap

theorem targetColumn_fixed (hF : IsSplitting D M F)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s) (p : Y × Y)
    (b : ArrowCoords D ≃ₗ[ℂ] ArrowCoords D) (G : ArrowCoords D →L[ℂ] ArrowCoords D)
    (hG : IsUnit G) (l : T →ₗ[ℂ] H) (hl : nullFrame (R (q p)) l) :
    fixedFrame (sumProjection R S (q p)) (targetColumn D M F (k p) b G l) := by
  have hw := fixedFrame_change (realized_frame hb p) b.toLinearMap b.bijective
  have h := fixedFrame_change hw (G.toLinearMap.comp (sumTarget D M F))
    ((unit_operator_bijective G hG).comp (sumTarget_bijective D M F hF))
  let e := (LinearEquiv.prodAssoc ℂ (SliceSpace D M.val F) (OrbitSpace D M) T).symm
  exact fixedFrame_change (target_frame (q p) h hl) e.toLinearMap e.bijective

theorem targetColumn_continuous
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s) (p : X → Y × Y)
    (b : X → ArrowCoords D ≃ₗ[ℂ] ArrowCoords D)
    (hb' : ∀ w, Continuous fun x => (⟨p x,b x w⟩ : (arrowHomBundle D hz P hα).TotalSpace))
    (G : X → ArrowCoords D →L[ℂ] ArrowCoords D) (hg : Continuous G)
    (l : X → T →ₗ[ℂ] H) (hl : ∀ t, Continuous fun x => l x t)
    (v : ColumnModel D M F T) :
    Continuous fun x => targetColumn D M F (k (p x)) (b x) (G x) (l x) v := by
  let J := fun x => (k (p x)).comp (b x).toLinearMap
  have hJ := joint_linear_continuity J (fun w => hb.2.1.comp (hb' w))
  have h : Continuous fun x => G x (sumTarget D M F (v.1,v.2.1)) :=
    hg.clm_apply continuous_const
  exact (hJ.comp (continuous_id.prodMk h)).prodMk (hl v.2.2)

theorem ambient_column_eval (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (k : Y × Y → ArrowCoords D →ₗ[ℂ] K) (p : Y × Y)
    (v : VertexSpace D) (w : H) (hw : R (q p) w = 0) :
    ambientOperator j r k (incidenceMatrix D hz P) p (j p v + w) =
      (k p (incidenceMatrix D hz P p v),w) := by
  obtain ⟨_,_,_,hj,hr⟩ := ha
  rw [← hr] at hw
  have hz' : r p w = 0 := (hj p _).symm.trans ((congrArg (r p) hw).trans (map_zero _))
  have h : r p (j p v + w) = v := by rw [map_add,hj,hz',add_zero]
  change (k p (incidenceMatrix D hz P p (r p (j p v + w))),j p v + w - j p (r p (j p v + w))) = _
  rw [h,add_comm (j p v) w,add_sub_cancel_right]

end KingWalterExperiment
