import KingWalterColumns
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Pivot sets for spanning tuples and the open minors on the quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix

abbrev Pivot (m b : ℕ) := Set.powersetCard (Fin m) b

variable {m b : ℕ}

def pivotEquiv (I : Pivot m b) : Fin b ≃ I.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact I.property)).symm

def pivot (I : Pivot m b) (k : Fin b) : Fin m := (pivotEquiv I k).val

theorem pivot_injective (I : Pivot m b) : Function.Injective (pivot I) :=
  Subtype.val_injective.comp (pivotEquiv I).injective

theorem pivot_mem (I : Pivot m b) (k : Fin b) : pivot I k ∈ I.val :=
  (pivotEquiv I k).property

theorem pivot_range (I : Pivot m b) : Set.range (pivot I) = (I.val : Set (Fin m)) := by
  ext j
  constructor
  · rintro ⟨k,rfl⟩
    exact pivot_mem I k
  · intro hj
    obtain ⟨k,hk⟩ := (pivotEquiv I).surjective ⟨j,hj⟩
    exact ⟨k,congrArg Subtype.val hk⟩

def pivotMinor (I : Pivot m b) (z : Columns m b) : SquareMatrix b :=
  Matrix.of fun k l => z (pivot I l) k

def hasPivot (I : Pivot m b) (z : Columns m b) : Prop := IsUnit (pivotMinor I z)

theorem pivot_span_iff (I : Pivot m b) (z : Columns m b) :
    hasPivot I z ↔ Submodule.span ℂ (z '' (I.val : Set (Fin m))) = ⊤ := by
  have h : (z '' (I.val : Set (Fin m))) = Set.range (pivotMinor I z).col := by
    rw [← pivot_range, ← Set.range_comp]
    rfl
  rw [h, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  exact Matrix.mulVec_surjective_iff_isUnit.symm

theorem pivot_full (I : Pivot m b) {z : Columns m b} (h : hasPivot I z) :
    Submodule.span ℂ (Set.range z) = ⊤ := by
  apply top_unique
  rw [← (pivot_span_iff I z).mp h]
  exact Submodule.span_mono (Set.image_subset_range z _)

theorem pivot_from_list (z : Columns m b) (p : Fin b → Fin m) (hp : Function.Injective p)
    (h : Submodule.span ℂ (Set.range (z ∘ p)) = ⊤) :
    ∃ I : Pivot m b, I.val = Finset.univ.image p ∧ hasPivot I z := by
  let I : Pivot m b := ⟨Finset.univ.image p, by
    change (Finset.univ.image p).card = b
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]⟩
  refine ⟨I,rfl,(pivot_span_iff I z).mpr ?_⟩
  have he : (I.val : Set (Fin m)) = Set.range p := by
    change (↑(Finset.univ.image p) : Set (Fin m)) = _
    simp
  rw [he, ← Set.range_comp]
  exact h

theorem pivot_of_basis {ι : Type} (z : Columns m b)
    (B : Basis ι ℂ (Space b)) (h : Set.range B ⊆ Set.range z) :
    ∃ I : Pivot m b, hasPivot I z := by
  classical
  let : Finite ι := Module.Finite.finite_basis B
  let : Fintype ι := Fintype.ofFinite ι
  have he : Fintype.card ι = b := by
    rw [← finrank_eq_card_basis B]
    simp [Space]
  let e : Fin b ≃ ι := (Fintype.equivFinOfCardEq he).symm
  have hx (k : Fin b) : ∃ j, z j = B (e k) := h ⟨e k,rfl⟩
  choose p hp using hx
  have hi : Function.Injective p := by
    intro i j hij
    apply e.injective
    apply B.injective
    rw [← hp, ← hp, hij]
  have hs : Submodule.span ℂ (Set.range (z ∘ p)) = ⊤ := by
    have eq : z ∘ p = B ∘ e := funext hp
    rw [eq, Function.Surjective.range_comp e.surjective, B.span_eq]
  obtain ⟨I,_,hI⟩ := pivot_from_list z p hi hs
  exact ⟨I,hI⟩

theorem full_has_pivot (z : FullColumns m b) : ∃ I : Pivot m b, hasPivot I z.val := by
  have h : ⊤ ≤ Submodule.span ℂ (Set.range z.val) := z.property.ge
  exact pivot_of_basis z.val (Basis.ofSpan h) (Basis.ofSpan_subset h)

theorem pivotMinor_continuous (I : Pivot m b) : Continuous (pivotMinor I) :=
  continuous_matrix fun k l =>
    (continuous_apply k).comp (continuous_apply (pivot I l))

theorem hasPivot_open (I : Pivot m b) : IsOpen {z | hasPivot I z} := by
  have h : {z | hasPivot I z} = {z | (pivotMinor I z).det ≠ 0} := by
    ext z
    exact (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
  rw [h]
  exact isOpen_ne_fun (pivotMinor_continuous I).matrix_det continuous_const

theorem pivotMinor_change (I : Pivot m b) (z w : Columns m b) (A : SquareMatrix b)
    (h : ∀ i, A *ᵥ z i = w i) :
    pivotMinor I w = A * pivotMinor I z := by
  apply Matrix.ext
  intro i j
  exact congrFun (h (pivot I j)).symm i

theorem pivot_invariant (G : Geometry) (I : Pivot m b) (z w : FullColumns m b)
    (h : columnProject G m b z = columnProject G m b w) (hz : hasPivot I z.val) :
    hasPivot I w.val := by
  obtain ⟨A,hA⟩ := (columnProject_fibers G z w).mp h
  unfold hasPivot
  rw [pivotMinor_change I z.val w.val A.val hA]
  exact A.isUnit.mul hz

end KingWalterExperiment
