import KingWalterThin
import KingWalterSection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The stable (1,b) presentation as the space of spanning tuples modulo GL(b). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerCanonicalKroneckerModuli
open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler KroneckerAllMPublishedDatum
open KroneckerScopedModuli KroneckerApplicationScope
open scoped Matrix

abbrev Columns (m b : ℕ) := Fin m → Space b
abbrev FullColumns (m b : ℕ) :=
  {z : Columns m b // Submodule.span ℂ (Set.range z) = ⊤}
abbrev ColumnStable (m b : ℕ) :=
  StableFamily (source m) (target m) (dimension 1 b) (character 1 b)
abbrev SquareMatrix (b : ℕ) := Matrix (Fin b) (Fin b) ℂ

variable {m b : ℕ}

def columnMatrices (z : Columns m b) (i : Fin m) : Matrix (Fin b) (Fin 1) ℂ :=
  Matrix.of fun j _ => z i j

def readColumns (M : Fin m → Matrix (Fin b) (Fin 1) ℂ) : Columns m b :=
  fun i j => M i j 0

theorem columnMatrices_read (M : Fin m → Matrix (Fin b) (Fin 1) ℂ) :
    columnMatrices (readColumns M) = M := by
  funext i
  apply Matrix.ext
  intro j k
  rw [Subsingleton.elim k 0]
  rfl

theorem column_apply (z : Columns m b) (i : Fin m) (v : Space 1) :
    Matrix.toLin' (columnMatrices z i) v = v 0 • z i := by
  funext j
  simp [Matrix.mulVec, dotProduct, columnMatrices, mul_comm]

theorem column_stability (z : Columns m b) :
    Stable (character 1 b)
      (toRepresentation (source m) (target m) (dimension 1 b) (columnMatrices z)) ↔
      Submodule.span ℂ (Set.range z) = ⊤ := by
  let R : KroneckerReflectionPairModel.PairRep m 1 b := fun i => Matrix.toLin' (columnMatrices z i)
  have ht : finrank ℂ (⊤ : Submodule ℂ (Space 1)) = 1 := by rw [finrank_top, oneSpace_rank]
  have hd : finrank ℂ (Space b) = b := by simp [Space]
  have images (W : Submodule ℂ (Space b)) (h : KroneckerReflectionPairModel.PairInvariant R ⊤ W) :
      Submodule.span ℂ (Set.range z) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hv := h i (fun _ => 1) (Submodule.mem_top)
    change Matrix.toLin' (columnMatrices z i) (fun _ => 1) ∈ W at hv
    rwa [column_apply, one_smul] at hv
  refine (KroneckerReflectionPairStability.stable_iff R).trans ?_
  constructor
  · intro hs
    let W := Submodule.span ℂ (Set.range z)
    have hi : KroneckerReflectionPairModel.PairInvariant R ⊤ W := by
      intro i x _
      rw [show R i x = x 0 • z i from column_apply z i x]
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    have hl := W.finrank_le
    apply Submodule.eq_top_of_finrank_eq
    change finrank ℂ W = _
    by_contra he
    have hw := hs ⊤ W hi (by omega) (by omega)
    rw [ht] at hw
    simp only [Nat.cast_one, mul_one, one_mul] at hw
    omega
  · intro hs U W hi hp hlt
    have hl := U.finrank_le
    by_cases hu : finrank ℂ U = 0
    · simp only [hu, Nat.cast_zero, Nat.cast_one, mul_zero, one_mul]
      omega
    · have hU : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [oneSpace_rank] at hl ⊢; omega)
      subst U
      have hW : W = ⊤ := top_unique (by rw [← hs]; exact images W hi)
      rw [hW,ht,finrank_top,hd] at hlt
      omega

def columnEquiv (m b : ℕ) : FullColumns m b ≃ₜ ColumnStable m b where
  toFun z := ⟨columnMatrices z.val, (column_stability z.val).mpr z.property⟩
  invFun M := ⟨readColumns M.val, (column_stability _).mp (by
    exact (congrArg (fun N : Fin m → Matrix (Fin b) (Fin 1) ℂ =>
      Stable (character 1 b) (toRepresentation (source m) (target m) (dimension 1 b) N))
      (columnMatrices_read M.val)).mpr M.property
    )⟩
  left_inv _ := rfl
  right_inv M := Subtype.ext (columnMatrices_read M.val)
  continuous_toFun := by
    have h : Continuous (fun z : FullColumns m b => columnMatrices z.val) :=
      continuous_pi fun i => continuous_matrix fun j _ =>
        (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
    exact h.subtype_mk _
  continuous_invFun := by
    have h (i : Fin m) : Continuous (fun M : ColumnStable m b =>
        (M.val i : Matrix (Fin b) (Fin 1) ℂ)) :=
      (continuous_apply i).comp continuous_subtypeVal
    exact (continuous_pi fun i => continuous_pi fun j => (h i).matrix_elem j (0 : Fin 1)).subtype_mk _

def columnProject (G : Geometry) (m b : ℕ) : FullColumns m b → G.space (datum m 1 b) :=
  (G.presentation (datum m 1 b)).project ∘ columnEquiv m b

theorem columnProject_quotient (G : Geometry) (m b : ℕ) :
    Topology.IsQuotientMap (columnProject G m b) :=
  (G.presentation (datum m 1 b)).quotient.comp (columnEquiv m b).isQuotientMap

theorem columnProject_open (G : Geometry) (m b : ℕ) :
    IsOpenMap (columnProject G m b) :=
  (Reineke.presentation_open (datum m 1 b) (G.presentation _)).comp (columnEquiv m b).isOpenMap

theorem columnProject_fibers (G : Geometry) (z w : FullColumns m b) :
    columnProject G m b z = columnProject G m b w ↔
      ∃ A : (SquareMatrix b)ˣ, ∀ i, A.val *ᵥ z.val i = w.val i := by
  refine ((G.presentation (datum m 1 b)).fibers (columnEquiv m b z) (columnEquiv m b w)).trans ?_
  change orbitRel (source m) (target m) (dimension 1 b) (character 1 b)
    (columnEquiv m b z) (columnEquiv m b w) ↔ _
  constructor
  · rintro ⟨g,hg⟩
    let A : (SquareMatrix b)ˣ := g 1
    let B : (SquareMatrix 1)ˣ := (g 0)⁻¹
    let c := B.val 0 0
    have h : c * (B⁻¹).val 0 0 = 1 := by
      have he := congrArg (fun M : SquareMatrix 1 => M 0 0) B.val_inv
      simpa [Matrix.mul_apply, c] using he
    have hc : c ≠ 0 := by intro hz; simp [hz] at h
    let S := Units.map (Matrix.scalar (Fin b)).toMonoidHom (Units.mk0 c hc)
    refine ⟨S * A, fun i => ?_⟩
    have he : A.val * columnMatrices z.val i * B.val = columnMatrices w.val i := congrFun hg i
    change (Matrix.diagonal (fun _ : Fin b => c) * A.val) *ᵥ z.val i = _
    funext j
    have hj := congrArg (fun M : Matrix (Fin b) (Fin 1) ℂ => M j 0) he
    simp only [Matrix.mul_apply, Fin.sum_univ_one, columnMatrices, Matrix.of_apply] at hj
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    change c * (∑ k, A.val j k * z.val i k) = w.val i j
    rw [mul_comm]
    exact hj
  · rintro ⟨A,hA⟩
    let g : Gauge (dimension 1 b) ℂ := Fin.cons 1 (fun _ => A)
    refine ⟨g, ?_⟩
    funext i
    change A.val * columnMatrices z.val i * (1 : SquareMatrix 1) = columnMatrices w.val i
    rw [Matrix.mul_one]
    apply Matrix.ext
    intro j k
    exact congrFun (hA i) j

end KingWalterExperiment
