import KroneckerRWGradedCharts
import KroneckerRWContinuousProjection

/-! Topological fixed-locus identification, for arbitrary integral arrow
weights on a finite quiver and an arbitrary nonzero dimension vector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerPublishedModuli KroneckerFiniteQuiverHom
open KroneckerCanonicalStableOrbit KroneckerRingQuiverFamilies
open KroneckerFiniteSupportInducedQuiver Topology
attribute [local instance] Classical.decEq Classical.propDecidable

namespace FixedMatrices
variable {Q : TypedQuiver} [Fintype Q.V] [Fintype Q.A]
    {w : Q.A → ℤ} {θ : Q.V → ℤ} {δ : Q.V → ℕ}
    (hd : ∃ v, 0 < δ v) (x : FixedMatrices Q w θ δ)

theorem continuous_decode (e : Q.A) (n : ℤ)
    (u : Fibre (x.index hd).val (Q.source e) n) :
    Continuous (fun y => (x.decode hd y).arrow (e,n) u) := by
  have hM : Continuous (fun y : x.chart hd => y.val.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hu : Continuous (fun y : x.chart hd =>
      (x.moving hd y).embed (Q.source e) n u) :=
    ((x.continuous_align hd (Q.source e)).comp continuous_subtypeVal).clm_apply
      (continuous_const (y := (x.frame hd).embed (Q.source e) n u))
  have hv := continuous_arrow (base Q θ δ) hM e hu
  have hi := Units.continuous_coe_inv.comp (x.continuous_unitAt hd (Q.target e))
  exact ((x.frame hd).proj (Q.target e) (n+w e)).continuous_of_finiteDimensional.comp
    (hi.clm_apply hv)

theorem continuous_decodedFamily : Continuous (x.decodedFamily hd) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro e
  apply continuous_matrix
  intro i j
  exact (continuous_apply i).comp
    (x.continuous_decode hd e.val.1 e.val.2 (Pi.single j 1))

theorem continuous_localLift : Continuous (x.localLift hd) :=
  continuous_sigmaMk.comp ((project_continuous _ _ _ _).comp (x.continuous_decodedFamily hd))

theorem quotient_toFixedPoint :
    IsQuotientMap (toFixedPoint (Q := Q) (w := w) (θ := θ) (δ := δ)) := by
  let D := base Q θ δ
  apply IsOpenMap.isQuotientMap
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    have he : toFixedPoint '' (Subtype.val ⁻¹' V : Set (FixedMatrices Q w θ δ)) =
        Subtype.val ⁻¹' (quotientMap D '' V) := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p.val,hp,rfl⟩
      · rintro ⟨M,hM,hz⟩
        exact ⟨⟨M, hz.symm ▸ z.property⟩,hM,Subtype.ext hz⟩
    rw [he]
    exact ((KingDimcaExperiment.isOpen_project D.source D.target D.dimension D.weight) V hV).preimage
      continuous_subtypeVal
  · exact ((project_continuous D.source D.target D.dimension D.weight).comp
      continuous_subtypeVal).subtype_mk (fun m => m.property)
  · rintro ⟨z,hz⟩
    obtain ⟨M,rfl⟩ := exists_family D z
    exact ⟨⟨M,hz⟩,rfl⟩

end FixedMatrices

variable (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A]
    (w : Q.A → ℤ) (θ : Q.V → ℤ) (δ : Q.V → ℕ) (hd : ∃ v, 0 < δ v)

theorem continuous_fromFixed : Continuous (fixedEquiv Q w θ δ hd).symm := by
  apply (FixedMatrices.quotient_toFixedPoint (Q := Q) (w := w) (θ := θ) (δ := δ)).continuous_iff.mpr
  let f := (fixedEquiv Q w θ δ hd).symm ∘ FixedMatrices.toFixedPoint
  apply continuous_iff_continuousAt.mpr
  intro x
  have H : ContinuousOn f (x.chart hd) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (x.continuous_localLift hd).congr
    intro y
    exact (fixedEquiv Q w θ δ hd).eq_symm_apply.mpr (x.project_localLift hd y)
  exact H.continuousAt ((x.open_chart hd).mem_nhds (x.mem_chart hd))

def fixedHomeomorph : UnionOfGrades Q w θ δ ≃ₜ ↥(fixed (base Q θ δ) w) where
  toEquiv := fixedEquiv Q w θ δ hd
  continuous_toFun := continuous_toFixed
  continuous_invFun := continuous_fromFixed Q w θ δ hd

end TorusLocalization
