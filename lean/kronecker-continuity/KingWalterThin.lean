import KroneckerReflectionPairStability
import KroneckerScopedModuli
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-! Stable Kronecker families of dimension (1,1) and their actual gauge orbits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerCanonicalKroneckerModuli
open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler KroneckerAllMPublishedDatum
open KroneckerScopedModuli KroneckerApplicationScope

abbrev Punctured (m : ℕ) := {z : Fin m → ℂ // z ≠ 0}

def scalarFibers {m : ℕ} {X : Type} (q : Punctured m → X) : Prop :=
  ∀ z w, q z = q w ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ j, w.val j = c * z.val j

abbrev ThinMatrix (m : ℕ) := Fin m → Matrix (Fin 1) (Fin 1) ℂ

abbrev ThinStable (m : ℕ) :=
  StableFamily (source m) (target m) (dimension 1 1) (character 1 1)

variable {m : ℕ}

def thinTuple (M : ThinMatrix m) : Fin m → ℂ := fun i => M i 0 0

def thinMatrix (z : Fin m → ℂ) : ThinMatrix m := fun i => Matrix.of fun _ _ => z i

theorem thinMatrix_tuple (M : ThinMatrix m) : thinMatrix (thinTuple M) = M := by
  funext i
  apply Matrix.ext
  intro j k
  rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
  rfl

theorem oneSpace_rank : finrank ℂ (Space 1) = 1 := by
  simp [Space]

theorem thin_apply (M : Matrix (Fin 1) (Fin 1) ℂ) (x : Space 1) :
    Matrix.toLin' M x 0 = M 0 0 * x 0 := by
  simp [Matrix.mulVec, dotProduct]

theorem thin_stable_iff (M : ThinMatrix m) :
    Stable (character 1 1) (toRepresentation (source m) (target m) (dimension 1 1) M) ↔
      thinTuple M ≠ 0 := by
  let R : KroneckerReflectionPairModel.PairRep m 1 1 := fun i => Matrix.toLin' (M i)
  refine (KroneckerReflectionPairStability.stable_iff R).trans ?_
  constructor
  · intro hs hz
    have hm : M = 0 := by
      rw [← thinMatrix_tuple M, hz]
      rfl
    have h : KroneckerReflectionPairModel.PairInvariant R ⊤ ⊥ := by
      intro i x _
      change Matrix.toLin' (M i) x = 0
      simp [hm]
    have hu : finrank ℂ (⊤ : Submodule ℂ (Space 1)) = 1 := by
      rw [finrank_top, oneSpace_rank]
    have h0 : finrank ℂ (⊥ : Submodule ℂ (Space 1)) = 0 := by simp
    have hw := hs ⊤ ⊥ h (by omega) (by omega)
    simp only [Nat.cast_one, one_mul] at hw
    omega
  · intro hz U W inv hp hlt
    simp only [Nat.cast_one, one_mul]
    by_contra! h
    have hu : finrank ℂ U = 1 := by omega
    have hw : finrank ℂ W = 0 := by omega
    have ht : U = ⊤ := Submodule.eq_top_of_finrank_eq (hu.trans oneSpace_rank.symm)
    let : Subsingleton W := (Module.finrank_zero_iff (R := ℂ)).mp hw
    apply hz
    funext i
    have hw' : R i (fun _ => 1) ∈ W := inv i _ (by rw [ht]; exact Submodule.mem_top)
    have he : R i (fun _ => 1) = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨_, hw'⟩ : W) 0)
    have h0 := congrFun he 0
    change Matrix.toLin' (M i) (fun _ => 1) 0 = 0 at h0
    rwa [thin_apply, mul_one] at h0

def thinEquiv (m : ℕ) : Punctured m ≃ₜ ThinStable m where
  toFun z := ⟨thinMatrix z.val, (thin_stable_iff _).mpr z.property⟩
  invFun M := ⟨thinTuple M.val, (thin_stable_iff _).mp M.property⟩
  left_inv _ := rfl
  right_inv M := Subtype.ext (thinMatrix_tuple M.val)
  continuous_toFun := by
    have h : Continuous (fun z : Punctured m => thinMatrix z.val) :=
      continuous_pi fun i => continuous_matrix fun _ _ =>
        (continuous_apply i).comp continuous_subtypeVal
    exact h.subtype_mk _
  continuous_invFun := by
    have h (i : Fin m) : Continuous (fun M : ThinStable m =>
        (M.val i : Matrix (Fin 1) (Fin 1) ℂ)) :=
      (continuous_apply i).comp continuous_subtypeVal
    exact (continuous_pi fun i => (h i).matrix_elem (0 : Fin 1) (0 : Fin 1)).subtype_mk _

theorem gauge_factor (M : ThinMatrix m) (g : Gauge (dimension 1 1) ℂ) :
    ∃ c : ℂ, ∀ i, thinTuple (gauge (source m) (target m) (dimension 1 1) g M) i =
      c * thinTuple M i := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := (g 1).val
  let B : Matrix (Fin 1) (Fin 1) ℂ := ((g 0)⁻¹).val
  refine ⟨A 0 0 * B 0 0, fun i => ?_⟩
  change (A * M i * B) 0 0 = _ * M i 0 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one]
  ring

theorem scale_gauge (z w : Punctured m) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ j, w.val j = c * z.val j) :
    orbitRel (source m) (target m) (dimension 1 1) (character 1 1)
      (thinEquiv m z) (thinEquiv m w) := by
  let g : Gauge (dimension 1 1) ℂ := fun v =>
    if v = 0 then 1 else Units.map
      (Matrix.scalar (Fin (dimension 1 1 v))).toMonoidHom (Units.mk0 c hc)
  refine ⟨g, ?_⟩
  funext i
  change Matrix.diagonal (fun _ : Fin 1 => c) * thinMatrix z.val i *
    (1 : Matrix (Fin 1) (Fin 1) ℂ) = thinMatrix w.val i
  rw [mul_one]
  apply Matrix.ext
  intro j k
  rw [Matrix.diagonal_mul]
  exact (he i).symm

def thinProject (G : Geometry) (m : ℕ) : Punctured m → G.space (datum m 1 1) :=
  (G.presentation (datum m 1 1)).project ∘ thinEquiv m

theorem thinProject_quotient (G : Geometry) (m : ℕ) :
    Topology.IsQuotientMap (thinProject G m) :=
  (G.presentation (datum m 1 1)).quotient.comp (thinEquiv m).isQuotientMap

theorem thinProject_fibers (G : Geometry) (m : ℕ) : scalarFibers (thinProject G m) := by
  intro z w
  refine ((G.presentation (datum m 1 1)).fibers (thinEquiv m z) (thinEquiv m w)).trans ?_
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨c, he⟩ := gauge_factor (thinMatrix z.val) g
    change gauge (source m) (target m) (dimension 1 1) g (thinMatrix z.val) =
      thinMatrix w.val at hg
    rw [hg] at he
    change ∀ i, w.val i = c * z.val i at he
    refine ⟨c, ?_, he⟩
    intro h
    apply w.property
    funext i
    rw [he i, h, zero_mul]
    rfl
  · rintro ⟨c, hc, he⟩
    exact scale_gauge z w c hc he

end KingWalterExperiment
