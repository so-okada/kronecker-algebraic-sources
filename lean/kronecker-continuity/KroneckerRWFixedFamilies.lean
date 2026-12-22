import KroneckerRWSheetComparison
import KroneckerRWStableLift
import KroneckerRWContinuousProjectors
import Mathlib.Analysis.Normed.Ring.Units

/-! Local coordinates for the normalized grading on the preimage of the
fixed locus in stable matrix space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerPublishedModuli KroneckerFiniteQuiverHom
open Topology
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev FixedMatrices (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A]
    (w : Q.A → ℤ) (θ : Q.V → ℤ) (δ : Q.V → ℕ) :=
  {M : St (base Q θ δ) // quotientMap (base Q θ δ) M ∈ fixed (base Q θ δ) w}

namespace FixedMatrices
variable {Q : TypedQuiver} [Fintype Q.V] [Fintype Q.A]
    {w : Q.A → ℤ} {θ : Q.V → ℤ} {δ : Q.V → ℕ}
    (hd : ∃ v, 0 < δ v) (x : FixedMatrices Q w θ δ)

abbrev rep : Representation Q.source Q.target δ := linear (base Q θ δ) x.val.val

def grade : Grading x.rep w :=
  ((fixed_iff_unique_normal (base Q θ δ) w x.val hd).mp x.property).choose

theorem normal : Normal (x.grade hd).vector :=
  ((fixed_iff_unique_normal (base Q θ δ) w x.val hd).mp x.property).choose_spec.1

theorem bound (p : Q.V × ℤ) (hp : p ∈ (x.grade hd).vector.support) :
    p.2 ∈ degreeRange Q w δ :=
  degree_bound Q w θ δ (Grading.stableIndex (Q := Q) (x.grade hd) x.val.property
    (x.normal hd)) p hp

def proj (v : Q.V) (n : ℤ) := LinearMap.toContinuousLinearMap ((x.grade hd).piece v n)

theorem continuous_proj (v : Q.V) (n : ℤ) :
    Continuous (fun y : FixedMatrices Q w θ δ => y.proj hd v n) :=
  CompactProjection.continuous_piece (base Q θ δ) (degreeRange Q w δ) w
    (fun y : FixedMatrices Q w θ δ => y.val.val)
    (continuous_subtypeVal.comp continuous_subtypeVal) (fun y => y.val.property)
    (fun y => y.grade hd) (fun y => y.normal hd) (fun y => y.bound hd) v n

/-- This operator identifies the grading at x with the one at y wherever
it is invertible. At x itself it is the identity. -/
def align (y : FixedMatrices Q w θ δ) (v : Q.V) : Space (δ v) →L[ℂ] Space (δ v) :=
  ∑ n ∈ degreeRange Q w δ, (y.proj hd v n).comp (x.proj hd v n)

theorem continuous_align (v : Q.V) : Continuous (fun y => x.align hd y v) :=
  continuous_finsetSum _ fun n _ => (continuous_proj hd v n).clm_comp continuous_const

theorem align_on (y : FixedMatrices Q w θ δ) (v : Q.V) (j : ℤ) (u : Space (δ v))
    (hu : u ∈ (x.grade hd).part v j) :
    x.align hd y v u = (y.grade hd).piece v j u := by
  by_cases hj : j ∈ degreeRange Q w δ
  · rw [align, sum_apply, Finset.sum_eq_single_of_mem j hj]
    · change (y.grade hd).piece v j ((x.grade hd).piece v j u) = _
      rw [Grading.piece_id _ _ _ hu]
    · intro n _ hn
      change (y.grade hd).piece v n ((x.grade hd).piece v n u) = 0
      rw [Grading.piece_on _ _ _ _ _ hu, ite_eq_right (Ne.symm hn), map_zero]
  · have ho : (v,j) ∉ (x.grade hd).vector.support := fun h => hj (x.bound hd _ h)
    have hz := ((x.grade hd).piece_id v j hu).symm.trans
      ((x.grade hd).piece_outside v j ho u)
    rw [hz,map_zero,map_zero]

theorem align_self (v : Q.V) : x.align hd x v = 1 := by
  have he : (x.align hd x v).toLinearMap = LinearMap.id := by
    apply (x.grade hd).on_parts
    intro n u hu
    exact (x.align_on hd x v n u hu).trans ((x.grade hd).piece_id v n hu)
  exact ContinuousLinearMap.ext fun u => LinearMap.congr_fun he u

def chart := { y : FixedMatrices Q w θ δ | ∀ v, IsUnit (x.align hd y v) }

theorem open_chart : IsOpen (x.chart hd) := by
  unfold chart
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun v => Units.isOpen.preimage (x.continuous_align hd v)

theorem mem_chart : x ∈ x.chart hd := fun v => (x.align_self hd v).symm ▸ isUnit_one

def unitAt (y : x.chart hd) (v : Q.V) := (y.property v).unit

theorem continuous_unitAt (v : Q.V) : Continuous (fun y => x.unitAt hd y v) := by
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  exact (x.continuous_align hd v).comp continuous_subtypeVal

def basis (y : x.chart hd) (v : Q.V) : Space (δ v) ≃ₗ[ℂ] Space (δ v) where
  toLinearMap := (x.align hd y.val v).toLinearMap
  invFun := (x.unitAt hd y v).inv
  left_inv u := DFunLike.congr_fun (x.unitAt hd y v).inv_val u
  right_inv u := DFunLike.congr_fun (x.unitAt hd y v).val_inv u

theorem basis_part (y : x.chart hd) (v : Q.V) (n : ℤ) (u : Space (δ v))
    (hu : u ∈ (x.grade hd).part v n) :
    x.basis hd y v u ∈ (y.val.grade hd).part v n := by
  change x.align hd y.val v u ∈ _
  rw [x.align_on hd y.val v n u hu]
  exact Grading.piece_mem _ _ _ _

theorem basis_project (y : x.chart hd) (v : Q.V) (n : ℤ) (u : Space (δ v)) :
    x.basis hd y v ((x.grade hd).piece v n u) =
      (y.val.grade hd).piece v n (x.basis hd y v u) := by
  have he : (x.basis hd y v).toLinearMap.comp ((x.grade hd).piece v n) =
      ((y.val.grade hd).piece v n).comp (x.basis hd y v).toLinearMap := by
    apply (x.grade hd).on_parts
    intro j z hz
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Grading.piece_on _ _ _ _ _ hz,
      Grading.piece_on _ _ _ _ _ (x.basis_part hd y v j z hz)]
    split <;> simp
  exact LinearMap.congr_fun he u

theorem symm_part (y : x.chart hd) (v : Q.V) (n : ℤ) (u : Space (δ v))
    (hu : u ∈ (y.val.grade hd).part v n) :
    (x.basis hd y v).symm u ∈ (x.grade hd).part v n := by
  have he : (x.grade hd).piece v n ((x.basis hd y v).symm u) = (x.basis hd y v).symm u := by
    apply (x.basis hd y v).injective
    rw [x.basis_project, LinearEquiv.apply_symm_apply, Grading.piece_id _ _ _ hu]
  exact he ▸ (x.grade hd).piece_mem v n ((x.basis hd y v).symm u)

end FixedMatrices
end TorusLocalization
