import RealSemialgebraic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
An explicit semialgebraic compactification for the triangulation input.
The coordinate map x ↦ x / (1 + |x|) is a homeomorphism onto the open unit
box. Every real semialgebraic set is therefore homeomorphic to a bounded
semialgebraic subset of a compact semialgebraic closure. No nonemptiness or
closedness of the original set is required.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set

def boundedCoordinate (x : ℝ) : ℝ := x / (1 + |x|)
def unboundedCoordinate (y : ℝ) : ℝ := y / (1 - |y|)

theorem abs_boundedCoordinate_lt_one (x : ℝ) : |boundedCoordinate x| < 1 := by
  have hp : 0 < 1 + |x| := by positivity
  rw [boundedCoordinate, abs_div, abs_of_pos hp]
  exact (div_lt_one hp).mpr (by linarith)

@[simp] theorem unboundedCoordinate_boundedCoordinate (x : ℝ) :
    unboundedCoordinate (boundedCoordinate x) = x := by
  have hp : 0 < 1 + |x| := by positivity
  have heq : 1 - |x| / (1 + |x|) = (1 + |x|)⁻¹ := by
    field_simp [ne_of_gt hp]; ring
  simp only [unboundedCoordinate, boundedCoordinate, abs_div, abs_of_pos hp, heq, div_inv_eq_mul]
  exact div_mul_cancel₀ x (ne_of_gt hp)

@[simp] theorem boundedCoordinate_unboundedCoordinate (y : ℝ) (hy : |y| < 1) :
    boundedCoordinate (unboundedCoordinate y) = y := by
  have hp : 0 < 1 - |y| := sub_pos.mpr hy
  have heq : 1 + |y| / (1 - |y|) = (1 - |y|)⁻¹ := by
    field_simp [ne_of_gt hp]; ring
  simp only [boundedCoordinate, unboundedCoordinate, abs_div, abs_of_pos hp, heq, div_inv_eq_mul]
  exact div_mul_cancel₀ y (ne_of_gt hp)

theorem continuous_boundedCoordinate : Continuous boundedCoordinate := by
  unfold boundedCoordinate
  apply continuous_id.div (continuous_const.add continuous_abs)
  intro x
  exact ne_of_gt (by positivity : (0 : ℝ) < 1 + |x|)

def boundedCoordinateHomeomorph : ℝ ≃ₜ {y : ℝ // |y| < 1} where
  toFun x := ⟨boundedCoordinate x, abs_boundedCoordinate_lt_one x⟩
  invFun y := unboundedCoordinate y.val
  left_inv := unboundedCoordinate_boundedCoordinate
  right_inv y := Subtype.ext (boundedCoordinate_unboundedCoordinate y.val y.property)
  continuous_toFun := continuous_boundedCoordinate.subtype_mk _
  continuous_invFun := continuous_subtypeVal.div
    (continuous_const.sub continuous_subtypeVal.abs)
    (fun y => ne_of_gt (sub_pos.mpr y.property))

theorem boundedCoordinate_eq_iff (x y : ℝ) :
    boundedCoordinate x = y ↔
      (0 ≤ x ∧ y * (1 + x) = x) ∨ (x ≤ 0 ∧ y * (1 - x) = x) := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · left
      refine ⟨hx, ?_⟩
      rw [← h, boundedCoordinate, abs_of_nonneg hx]
      exact div_mul_cancel₀ x (by positivity)
    · right
      have hx' : x ≤ 0 := (lt_of_not_ge hx).le
      refine ⟨hx', ?_⟩
      rw [← h, boundedCoordinate, abs_of_nonpos hx']
      exact div_mul_cancel₀ x (by linarith)
  · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
    · rw [boundedCoordinate, abs_of_nonneg hx]
      exact (div_eq_iff (by positivity : (1 + x : ℝ) ≠ 0)).mpr h.symm
    · rw [boundedCoordinate, abs_of_nonpos hx]
      exact (div_eq_iff (by linarith : (1 - x : ℝ) ≠ 0)).mpr h.symm

variable (σ : Type)

def boundedCoordinates (x : σ → ℝ) : σ → ℝ := fun i => boundedCoordinate (x i)
def boundedImage (S : Set (σ → ℝ)) : Set (σ → ℝ) := boundedCoordinates σ '' S
def compactEnvelope (S : Set (σ → ℝ)) : Set (σ → ℝ) := closure (boundedImage σ S)

theorem continuous_boundedCoordinates : Continuous (boundedCoordinates σ) :=
  continuous_pi fun i => continuous_boundedCoordinate.comp (continuous_apply i)

theorem boundedImage_abs_lt_one {S : Set (σ → ℝ)} {y : σ → ℝ}
    (hy : y ∈ boundedImage σ S) (i : σ) : |y i| < 1 := by
  obtain ⟨x, _, rfl⟩ := hy
  exact abs_boundedCoordinate_lt_one (x i)

/-- An actual homeomorphism, including the empty set and zero coordinates. -/
def boundedSetHomeomorph (S : Set (σ → ℝ)) : S ≃ₜ boundedImage σ S where
  toFun x := ⟨boundedCoordinates σ x.val, mem_image_of_mem _ x.property⟩
  invFun y := ⟨fun i => unboundedCoordinate (y.val i), by
    obtain ⟨x, hx, hxy⟩ := y.property
    have heq : (fun i => unboundedCoordinate (y.val i)) = x := by
      rw [← hxy]
      funext i
      exact unboundedCoordinate_boundedCoordinate (x i)
    rw [heq]
    exact hx⟩
  left_inv x := Subtype.ext (funext fun i => unboundedCoordinate_boundedCoordinate (x.val i))
  right_inv y := Subtype.ext (funext fun i =>
    boundedCoordinate_unboundedCoordinate (y.val i) (boundedImage_abs_lt_one σ y.property i))
  continuous_toFun := ((continuous_boundedCoordinates σ).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply ((continuous_apply i).comp continuous_subtypeVal).div
      (continuous_const.sub (((continuous_apply i).comp continuous_subtypeVal).abs))
    intro y
    exact ne_of_gt (sub_pos.mpr (boundedImage_abs_lt_one σ y.property i))

theorem isCompact_compactEnvelope (S : Set (σ → ℝ)) : IsCompact (compactEnvelope σ S) := by
  apply (isCompact_Icc : IsCompact (Icc (fun _ : σ => (-1 : ℝ)) (fun _ => 1))).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro y hy
  exact ⟨fun i => (abs_lt.mp (boundedImage_abs_lt_one σ hy i)).1.le,
    fun i => (abs_lt.mp (boundedImage_abs_lt_one σ hy i)).2.le⟩

variable [Fintype σ]

theorem boundedCoordinates_isSemialgebraicMap : TauCeti.IsSemialgebraicMap (boundedCoordinates σ) := by
  classical
  rw [TauCeti.isSemialgebraicMap_def]
  have h := TauCeti.IsSemialgebraic.iInter fun i : σ =>
    ((TauCeti.isSemialgebraic_eval_nonneg (R := ℝ) (MvPolynomial.X (Sum.inl i))).inter
      (TauCeti.isSemialgebraic_eval_eq_zero
        (MvPolynomial.X (Sum.inr i) * (1 + MvPolynomial.X (Sum.inl i)) -
          MvPolynomial.X (Sum.inl i)))).union
    ((TauCeti.isSemialgebraic_eval_nonneg (-MvPolynomial.X (Sum.inl i))).inter
      (TauCeti.isSemialgebraic_eval_eq_zero
        (MvPolynomial.X (Sum.inr i) * (1 - MvPolynomial.X (Sum.inl i)) -
          MvPolynomial.X (Sum.inl i))))
  convert h using 1
  ext z
  simp only [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn, mem_univ, true_and,
    funext_iff, mem_iInter, mem_union, mem_inter_iff, mem_ofPred_eq, MvPolynomial.eval_X, map_sub,
    map_mul, map_add, map_one, map_neg, sub_eq_zero, neg_nonneg]
  change (∀ i, boundedCoordinate (z (Sum.inl i)) = z (Sum.inr i)) ↔ _
  exact forall_congr' fun i => boundedCoordinate_eq_iff _ _

theorem boundedImage_isSemialgebraic {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic (boundedImage σ S) :=
  (boundedCoordinates_isSemialgebraicMap σ).isSemialgebraic_image hS

theorem compactEnvelope_isSemialgebraic {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic (compactEnvelope σ S) :=
  (boundedImage_isSemialgebraic σ hS).closure

end KingDimcaExperiment

#print axioms KingDimcaExperiment.boundedCoordinateHomeomorph
#print axioms KingDimcaExperiment.boundedSetHomeomorph
#print axioms KingDimcaExperiment.isCompact_compactEnvelope
#print axioms KingDimcaExperiment.boundedCoordinates_isSemialgebraicMap
#print axioms KingDimcaExperiment.boundedImage_isSemialgebraic
#print axioms KingDimcaExperiment.compactEnvelope_isSemialgebraic
