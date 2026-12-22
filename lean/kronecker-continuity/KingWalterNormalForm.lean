import KingWalterSplitting
import Mathlib.Analysis.Normed.Ring.Units

/-!
In a common slice the commutation map is equivalent to the sum of an identity
block and the column x - y. The change in the codomain is invertible on an
open neighbourhood of the centre, including at the diagonal itself.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace KingWalterExperiment
open KroneckerScopedModuli
open scoped Topology

variable (D : Datum) (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)

def straightener (p : Pairs D) : ArrowCoords D →L[ℂ] ArrowCoords D :=
  1 + (pairedComplex D p).comp (F.comp ((tangent D M.val).comp F))

theorem straightener_continuous : Continuous (straightener D M F) := by
  rw [continuous_clm_apply]
  intro z
  exact continuous_const.add ((pairedComplex D).continuous.clm_apply
    (continuous_const (y := F (tangent D M.val (F z)))))

theorem straightener_units :
    ∃ U : Set (ArrowCoords D), IsOpen U ∧ (0 : ArrowCoords D) ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, IsUnit (straightener D M F (x,y)) := by
  have ho : IsOpen {p | IsUnit (straightener D M F p)} :=
    Units.isOpen.preimage (straightener_continuous D M F)
  have h0 : (0,0) ∈ {p | IsUnit (straightener D M F p)} := by
    change IsUnit (straightener D M F 0)
    simp [straightener]
  obtain ⟨A, B, ha, ha0, hb, hb0, hab⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds h0)
  exact ⟨A ∩ B, ha.inter hb, ⟨ha0,hb0⟩, fun _ hx _ hy => hab ⟨hx.1,hy.2⟩⟩

theorem local_block_formula (hF : IsSplitting D M F)
    (x y : SliceSpace D M.val F) (c : ℂ) (k : OrbitSpace D M) :
    pairedComplex D (repCoords D M + x.val, repCoords D M + y.val) (sumSource D M F (c,k)) =
      straightener D M F (x.val, y.val) (sumTarget D M F (c • (x - y),k)) := by
  let A := repCoords D M
  let J := tangent D M.val
  let L := pairedComplex D (x.val, y.val)
  have hx : J (F x.val) = 0 := split_zero D M F hF x
  have hy : J (F y.val) = 0 := split_zero D M F hF y
  have hk : J (F k.val) = k.val := split_fixed D M F hF k
  have h : J (F (c • (x.val - y.val) + k.val)) = k.val := by
    rw [map_add, map_smul, map_sub, map_add, map_smul, map_sub, hx, hy, hk, sub_zero,
      smul_zero, zero_add]
  have hj : J (vertexIdentity D) = 0 := (complex_identity D A A).trans (sub_self _)
  have hl : L (vertexIdentity D) = x.val - y.val := complex_identity D _ _
  rw [show (repCoords D M + x.val, repCoords D M + y.val) = (A,A) + (x.val,y.val) from rfl,
    map_add, add_apply]
  change J (c • vertexIdentity D + F k.val) + L (c • vertexIdentity D + F k.val) =
    (c • (x.val - y.val) + k.val) + L (F (J (F (c • (x.val - y.val) + k.val))))
  rw [h, map_add, map_smul, hj, hk, smul_zero, zero_add, map_add, map_smul, hl]
  abel

end KingWalterExperiment
