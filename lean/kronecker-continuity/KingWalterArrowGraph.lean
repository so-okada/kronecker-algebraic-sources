import KingWalterPivots

/-! A linear map encoded by a single full tuple of target vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

variable {r s a d : ℕ}

theorem determined_by_columns (z : FullColumns r a)
    (A B : Matrix (Fin d) (Fin a) ℂ) (h : ∀ i, A *ᵥ z.val i = B *ᵥ z.val i) :
    A = B := by
  obtain ⟨I,hI⟩ := full_has_pivot z
  have he : A * pivotMinor I z.val = B * pivotMinor I z.val := by
    apply Matrix.ext
    intro i j
    exact congrFun (h (pivot I j)) i
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hI
  have ha := congrArg (fun M : Matrix (Fin d) (Fin a) ℂ => M * (pivotMinor I z.val)⁻¹) he
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one] using ha

def graphColumns (z : FullColumns r a) (w : FullColumns s d)
    (M : Matrix (Fin d) (Fin a) ℂ) : Columns (s+r) d :=
  fun l => Sum.elim w.val (fun j => M *ᵥ z.val j) (finSumFinEquiv.symm l)

def graphFrame (z : FullColumns r a) (w : FullColumns s d)
    (M : Matrix (Fin d) (Fin a) ℂ) : FullColumns (s+r) d :=
  ⟨graphColumns z w M, by
    apply top_unique
    rw [← w.property]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨finSumFinEquiv (Sum.inl j : Fin s ⊕ Fin r),by simp [graphColumns]⟩⟩

theorem graphFrame_continuous {X : Type} [TopologicalSpace X]
    {z : X → FullColumns r a} {w : X → FullColumns s d}
    {M : X → Matrix (Fin d) (Fin a) ℂ} (hz : Continuous z) (hw : Continuous w)
    (hm : Continuous M) : Continuous (fun x => graphFrame (z x) (w x) (M x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro l
  change Continuous (fun x => graphColumns (z x) (w x) (M x) l)
  unfold graphColumns
  cases finSumFinEquiv.symm l with
  | inl i => exact (continuous_apply i).comp (continuous_subtypeVal.comp hw)
  | inr j => exact hm.matrix_mulVec ((continuous_apply j).comp (continuous_subtypeVal.comp hz))

theorem graphFrame_iff (G : Geometry) (z z' : FullColumns r a) (w w' : FullColumns s d)
    (M N : Matrix (Fin d) (Fin a) ℂ) (A : (SquareMatrix a)ˣ) (B : (SquareMatrix d)ˣ)
    (ha : ∀ i, A.val *ᵥ z.val i = z'.val i) (hb : ∀ i, B.val *ᵥ w.val i = w'.val i) :
    columnProject G _ _ (graphFrame z w M) = columnProject G _ _ (graphFrame z' w' N) ↔
      B.val * M = N * A.val := by
  rw [columnProject_fibers]
  constructor
  · rintro ⟨C,hC⟩
    change ∀ i, C.val *ᵥ graphColumns z w M i = graphColumns z' w' N i at hC
    have hc : C.val = B.val := by
      apply determined_by_columns w
      intro i
      rw [hb]
      simpa [graphColumns] using hC (finSumFinEquiv (Sum.inl i : Fin s ⊕ Fin r))
    apply determined_by_columns z
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, ← hc]
    simpa [graphColumns] using hC (finSumFinEquiv (Sum.inr i : Fin s ⊕ Fin r))
  · intro he
    refine ⟨B,fun l => ?_⟩
    change B.val *ᵥ graphColumns z w M l = graphColumns z' w' N l
    unfold graphColumns
    cases finSumFinEquiv.symm l with
    | inl i => exact hb i
    | inr j =>
      change B.val *ᵥ M *ᵥ z.val j = N *ᵥ z'.val j
      rw [Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec,ha]

end KingWalterExperiment
