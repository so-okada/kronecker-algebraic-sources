import KingWalterSection
import KingWalterComplex

/-! Continuous linear coordinates for the two terms of the diagonal complex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace KingWalterExperiment
open KroneckerScopedModuli
open Module

variable (D : Datum) (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)

abbrev OrbitSpace := LinearMap.range (tangent D (repCoords D M)).toLinearMap

def IsSplitting : Prop :=
  ∀ v, tangent D M.val (F (tangent D M.val v)) = tangent D M.val v

theorem split_fixed (hF : IsSplitting D M F) (k : OrbitSpace D M) :
    tangent D M.val (F k.val) = k.val := by
  obtain ⟨v,hv⟩ := k.property
  rw [← hv]
  exact hF v

theorem split_zero (hF : IsSplitting D M F) (x : SliceSpace D M.val F) :
    tangent D M.val (F x.val) = 0 := by
  obtain ⟨v,hv⟩ := x.property
  rw [← hv]
  change tangent D M.val (F (v - tangent D M.val (F v))) = 0
  rw [map_sub, map_sub, hF (F v), sub_self]

def sumTarget : (SliceSpace D M.val F × OrbitSpace D M) →ₗ[ℂ] ArrowCoords D where
  toFun p := p.1.val + p.2.val
  map_add' p q := by
    change (p.1.val + q.1.val) + (p.2.val + q.2.val) = (p.1.val + p.2.val) + (q.1.val + q.2.val)
    abel
  map_smul' c p := (smul_add c p.1.val p.2.val).symm

theorem sumTarget_bijective (hF : IsSplitting D M F) :
    Function.Bijective (sumTarget D M F) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,k⟩ he
    change x.val + k.val = 0 at he
    have hk := congrArg (tangent D M.val) (congrArg F he)
    rw [map_add, map_add, map_zero, map_zero, split_zero D M F hF x, split_fixed D M F hF k,
      zero_add] at hk
    rw [hk, add_zero] at he
    exact Prod.ext (Subtype.ext he) (Subtype.ext hk)
  · intro v
    exact ⟨(⟨transverse D M.val F v, v, rfl⟩, ⟨tangent D M.val (F v), F v, rfl⟩),
      sub_add_cancel v (tangent D M.val (F v))⟩

def sumSource : (ℂ × OrbitSpace D M) →ₗ[ℂ] VertexSpace D where
  toFun p := p.1 • vertexIdentity D + F p.2.val
  map_add' p q := by
    change (p.1 + q.1) • vertexIdentity D + F (p.2.val + q.2.val) =
      (p.1 • vertexIdentity D + F p.2.val) + (q.1 • vertexIdentity D + F q.2.val)
    rw [add_smul, map_add]
    abel
  map_smul' c p := by
    change (c * p.1) • vertexIdentity D + F (c • p.2.val) =
      c • (p.1 • vertexIdentity D + F p.2.val)
    rw [map_smul, smul_add, mul_smul]

theorem sumSource_bijective (hz : Nonzero D) (hF : IsSplitting D M F) :
    Function.Bijective (sumSource D M F) := by
  have hid : tangent D M.val (vertexIdentity D) = 0 :=
    (complex_identity D M.val M.val).trans (sub_self _)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨c,k⟩ he
    change c • vertexIdentity D + F k.val = 0 at he
    have hk := congrArg (tangent D M.val) he
    rw [map_add, map_smul, hid, smul_zero, zero_add, split_fixed D M F hF k, map_zero] at hk
    rw [hk, map_zero, add_zero] at he
    exact Prod.ext ((smul_eq_zero.mp he).resolve_right (unit_vertex_ne D hz)) (Subtype.ext hk)
  · intro f
    let J := tangent D M.val
    obtain ⟨c,hc⟩ := kernel_scalar D hz M (f - F (J f)) (by
      change J (f - F (J f)) = 0
      rw [map_sub, show J (F (J f)) = J f from hF f, sub_self])
    exact ⟨(c, ⟨J f, f, rfl⟩), (sub_eq_iff_eq_add.mp hc).symm⟩

theorem slice_dimension (hz : Nonzero D) (hF : IsSplitting D M F) :
    finrank ℂ (SliceSpace D M.val F) + (∑ v, D.dimension v * D.dimension v) =
    (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) + 1 := by
  have h1 := (LinearEquiv.ofBijective _ (sumSource_bijective D M F hz hF)).finrank_eq
  have h2 := (LinearEquiv.ofBijective _ (sumTarget_bijective D M F hF)).finrank_eq
  have hv : finrank ℂ (VertexSpace D) = ∑ v, D.dimension v * D.dimension v :=
    blocks_dimension D id id
  have ha : finrank ℂ (ArrowCoords D) =
      ∑ a, D.dimension (D.source a) * D.dimension (D.target a) :=
    blocks_dimension D D.source D.target
  rw [finrank_prod, finrank_self, hv] at h1
  rw [finrank_prod, ha] at h2
  omega

end KingWalterExperiment
