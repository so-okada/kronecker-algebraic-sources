import KroneckerBLMMRPrimitive
import KroneckerCanonicalKroneckerModuli

/-!
# Stability for a one-dimensional source

The arrow values on the constant-one vector span the sink exactly when the
representation is stable. This also determines when the canonical orbit
space is nonempty.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive
open KroneckerCanonicalKroneckerModuli KroneckerFiniteQuiverHom
open KroneckerReflectionPairModel Module

variable {m b : ℕ}

def axisVector (R : KroneckerFiniteQuiverHom.Representation (source m) (target m) (dimension 1 b))
    (i : Fin m) : Space b :=
  fromRepresentation R i (fun _ => 1)

def Spans (R : KroneckerFiniteQuiverHom.Representation (source m) (target m) (dimension 1 b)) : Prop :=
  Submodule.span ℂ (Set.range (axisVector R)) = ⊤

private theorem axis_pair_stable
    (R : KroneckerFiniteQuiverHom.Representation (source m) (target m) (dimension 1 b)) :
    Stable (character 1 b) R ↔ PairStable (fromRepresentation R) :=
  KroneckerReflectionPairStability.stable_iff (fromRepresentation R)

theorem stable_iff_spans
    (R : KroneckerFiniteQuiverHom.Representation (source m) (target m) (dimension 1 b)) :
    Stable (character 1 b) R ↔ Spans R := by
  rw [axis_pair_stable]
  constructor
  · intro h
    have hs := KroneckerReflectionStableSurjectivity.incoming_surjective
      (fromRepresentation R) (by decide) h
    unfold Spans
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    change (∑ i, fromRepresentation R i (x i)) ∈ Submodule.span ℂ (Set.range (axisVector R))
    apply Submodule.sum_mem
    intro i _
    have he : x i = x i 0 • (fun _ : Fin 1 => (1 : ℂ)) := by
      funext j
      rw [Subsingleton.elim j 0]
      simp
    rw [he, map_smul]
    have hv : axisVector R i ∈ Submodule.span ℂ (Set.range (axisVector R)) :=
      Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ hv
  · intro h U W hi hn hp
    have hu : finrank ℂ U ≤ 1 := by simpa [Space] using U.finrank_le
    by_cases hz : finrank ℂ U = 0
    · simp only [hz, Nat.cast_zero, Nat.cast_one, mul_zero, one_mul]
      omega
    have hu' : finrank ℂ U = 1 := by omega
    have hU : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [Space] using hu')
    have hW : W = ⊤ := by
      apply top_unique
      unfold Spans at h
      rw [← h]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hi i (fun _ => 1) (by simp [hU])
    have hw : finrank ℂ W = b := by
      calc
        _ = finrank ℂ (⊤ : Submodule ℂ (Space b)) :=
          congrArg (fun P : Submodule ℂ (Space b) => finrank ℂ P) hW
        _ = b := by rw [finrank_top]; simp [Space]
    omega

theorem empty_beyond (h : m < b) : IsEmpty (space m 1 b) := by
  constructor
  intro q
  obtain ⟨R,hR⟩ := (space_nonempty_iff m 1 b).mp ⟨q⟩
  have hb := KroneckerReflectionKernelDimension.sink_bound
    (fromRepresentation R) (by decide) ((axis_pair_stable R).mp hR)
  omega

theorem axis_nonempty_of_le (h : b ≤ m) : Nonempty (space m 1 b) := by
  let B := Pi.basisFun ℂ (Fin b)
  let v : Fin m → Space b := fun i => if hi : i.val < b then B ⟨i.val,hi⟩ else 0
  let e : Space 1 →ₗ[ℂ] ℂ := LinearMap.proj (0 : Fin 1)
  let F : PairRep m 1 b := fun i => e.smulRight (v i)
  apply (space_nonempty_iff m 1 b).mpr
  refine ⟨toRepresentation F, (stable_iff_spans _).mpr ?_⟩
  have he : axisVector (toRepresentation F) = v := by
    funext i
    change (1 : ℂ) • v i = v i
    exact one_smul ℂ _
  unfold Spans
  rw [he]
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, ?_⟩
  simp [v, i.isLt]

theorem axis_nonempty (m : ℕ) (_hm : 0 < m) : Nonempty (space m 1 m) :=
  axis_nonempty_of_le le_rfl

end BLMMRPrimitive
end
