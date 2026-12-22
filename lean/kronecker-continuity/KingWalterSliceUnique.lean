import KingWalterSliceLinear

/-! Uniqueness in the local slice follows by perturbing the injective part of
the commutation map. This also accounts for arbitrary isomorphisms that are
far from the identity.

Compare King–Walter (1995), §3, proof of Theorem 3, for scalar
endomorphisms of stable representations and the orbit differential.
Here `kernel_scalar` identifies its kernel. The perturbation estimate
then gives uniqueness in the analytic slice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KingDimcaExperiment
open scoped Matrix.Norms.Elementwise Topology

def repCoords (D : Datum) (N : Representatives D) : ArrowCoords D := N.val

theorem kernel_scalar (D : Datum) (hz : Nonzero D) (M : Representatives D)
    (f : VertexSpace D) (hf : tangent D M.val f = 0) : ∃ c : ℂ, f = c • vertexIdentity D := by
  let φ := morphismOfCommutation D.source D.target D.dimension M.val M.val f hf
  obtain ⟨c, hc⟩ := KroneckerFiniteQuiverHom.stable_endomorphism_scalar M.property
    (positive_vertex D hz) φ
  refine ⟨c, ?_⟩
  funext v
  have h : (f v : Matrix (Fin (D.dimension v)) (Fin (D.dimension v)) ℂ) =
      c • (1 : Matrix (Fin (D.dimension v)) (Fin (D.dimension v)) ℂ) := by
    apply Matrix.toLin'.injective
    rw [map_smul]
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_one]
    exact hc v
  exact h

theorem strict_small_kernel {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [NormedSpace ℂ E] [NormedSpace ℂ V] (P : E →L[ℂ] E) (L : V →L[ℂ] E) (F : E →L[ℂ] V)
    (h : ‖P‖ * ‖L‖ * ‖F‖ < 1) (x : E) (hx : x + P (L (F x)) = 0) : x = 0 := by
  by_contra hn
  have he : ‖x‖ = ‖P (L (F x))‖ := by
    exact (congrArg norm (eq_neg_of_add_eq_zero_left hx)).trans (norm_neg _)
  apply lt_irrefl ‖x‖
  calc
    ‖x‖ = ‖P (L (F x))‖ := he
    _ ≤ ‖P‖ * ‖L (F x)‖ := P.le_opNorm _
    _ ≤ ‖P‖ * (‖L‖ * ‖F x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖P‖ * (‖L‖ * (‖F‖ * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _))
        (norm_nonneg _)
    _ = ‖P‖ * ‖L‖ * ‖F‖ * ‖x‖ := by ring
    _ < ‖x‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h

theorem slice_separation (D : Datum) (hz : Nonzero D) (M : Representatives D)
    (F : ArrowCoords D →L[ℂ] VertexSpace D)
    (hF : ∀ v, tangent D M.val (F (tangent D M.val v)) = tangent D M.val v)
    (x y : ArrowCoords D) (hx : tangent D M.val (F x) = 0) (hy : tangent D M.val (F y) = 0)
    (hsmall : ‖(tangent D M.val).comp F‖ * ‖pairedComplex D (x,y)‖ * ‖F‖ < 1)
    (g : BasisChanges D) (hg : basisAction D g (repCoords D M + x) = repCoords D M + y) : x = y := by
  let f : VertexSpace D := fun v => (g v).val
  let J := tangent D M.val
  let k := J f
  let P := J.comp F
  let L := pairedComplex D (x,y)
  have he : pairedComplex D (repCoords D M + x, repCoords D M + y) f = 0 := by
    have heq := gauge_commutes D.source D.target D.dimension g (repCoords D M + x)
    unfold basisAction at hg
    rw [hg] at heq
    exact heq
  rw [show (repCoords D M + x, repCoords D M + y) = (repCoords D M,repCoords D M) + (x,y) from rfl, map_add,
    add_apply] at he
  change k + L f = 0 at he
  obtain ⟨c, hc⟩ := kernel_scalar D hz M (f - F k) (by
    rw [map_sub, hF f, sub_self])
  have hL : L (f - F k) = c • (x - y) := by
    rw [hc, map_smul]
    exact congrArg (fun z : ArrowCoords D => c • z) (complex_identity D x y)
  have hP : P (L f) = P (L (F k)) := by
    have h := congrArg P hL
    have hx' : P x = 0 := hx
    have hy' : P y = 0 := hy
    rw [map_sub, map_sub, map_smul, map_sub, hx', hy', sub_zero, smul_zero] at h
    exact sub_eq_zero.mp h
  have hk : k = 0 := by
    apply strict_small_kernel P L F hsmall k
    have h := congrArg P he
    rw [map_add, map_zero, hP, show P k = k from hF f] at h
    exact h
  rw [hk, map_zero, sub_zero] at hc
  have hne : c ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := positive_vertex D hz
    apply gauge_vertexMap_nonzero D.dimension ⟨v,hv.ne'⟩ g
    rw [h, zero_smul] at hc
    exact hc
  rw [hk, zero_add] at he
  rw [hk, map_zero, sub_zero, he] at hL
  exact sub_eq_zero.mp (smul_eq_zero.mp hL.symm |>.resolve_left hne)

theorem slice_neighborhood (D : Datum) (hz : Nonzero D) (M : Representatives D)
    (F : ArrowCoords D →L[ℂ] VertexSpace D)
    (hF : ∀ v, tangent D M.val (F (tangent D M.val v)) = tangent D M.val v) :
    ∃ V : Set (ArrowCoords D), IsOpen V ∧ 0 ∈ V ∧
      ∀ u v, transverse D M.val F u ∈ V → transverse D M.val F v ∈ V →
      ∀ g : BasisChanges D,
        basisAction D g (repCoords D M + transverse D M.val F u) =
          repCoords D M + transverse D M.val F v →
        transverse D M.val F u = transverse D M.val F v := by
  let H (p : Pairs D) := ‖(tangent D M.val).comp F‖ * ‖pairedComplex D p‖ * ‖F‖
  have hc : Continuous H :=
    (continuous_const.mul (pairedComplex D).continuous.norm).mul continuous_const
  have ho : IsOpen {p | H p < 1} := isOpen_lt hc continuous_const
  have h0 : H (0,0) < 1 := by
    change H 0 < 1
    simp [H]
  obtain ⟨A, B, ha, ha0, hb, hb0, hp⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds h0)
  have ht (u : ArrowCoords D) : tangent D M.val (F (transverse D M.val F u)) = 0 := by
    change tangent D M.val (F (u - tangent D M.val (F u))) = 0
    rw [map_sub, map_sub, hF, sub_self]
  exact ⟨A ∩ B, ha.inter hb, ⟨ha0, hb0⟩, fun u v hu hv =>
    slice_separation D hz M F hF _ _ (ht u) (ht v) (hp ⟨hu.1, hv.2⟩)⟩

end KingWalterExperiment
