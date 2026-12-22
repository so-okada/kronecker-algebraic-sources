import KroneckerRWEulerReduction
import KroneckerRWCircleTrace

/-! Two precise formulations of the localization step. A rotation homotopic
to the identity gives the trace calculation. For an open neighborhood of
the fixed space, Mayer–Vietoris isolates the two complements to compare. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerPublishedModuli KroneckerOrdinarySingularEuler KingDimcaExperiment

variable (D : Datum) (w : D.A → ℤ)

theorem euler_fixed_iff_trace (hd : Nonzero D) {a : ℤ}
    (hf : HasEuler ↥{x | rotationMap D w x = x} a) :
    EulerFixed D w ↔ rotationTrace D w = (a : ℚ) := by
  rw [← fixed_eq_rotation D w (positive_vertex hd)] at hf
  have ht : rotationTrace D w = (chi D : ℚ) :=
    rotation_trace D w (Classical.choice (KingDimcaExperiment.stable_quotient_realization D)).canonicalAdmissible
  rw [ht]
  constructor
  · intro h
    exact congrArg (fun n : ℤ => (n : ℚ)) (HasEuler.unique h hf)
  · intro h
    have he : chi D = a := by exact_mod_cast h
    rw [EulerFixed,he]
    exact hf

theorem euler_fixed_iff_complements {a b c : ℤ} (U : Set (canonical D)) (ho : IsOpen U)
    (hs : fixed D w ⊆ U) (e : ContinuousMap.HomotopyEquiv U ↥(fixed D w))
    (hf : HasEuler ↥(fixed D w) a)
    (hx : HasEuler ↥((fixed D w)ᶜ : Set (canonical D)) b)
    (hu : HasEuler ↥(U ∩ (fixed D w)ᶜ : Set (canonical D)) c) :
    EulerFixed D w ↔ b = c := by
  have hcover (x : canonical D) : x ∈ U ∨ x ∈ (fixed D w)ᶜ :=
    (Classical.em (x ∈ fixed D w)).imp_left (fun h => hs h)
  have h := HasEuler.cover U (fixed D w)ᶜ ho (closed_fixed D w).isOpen_compl
    hcover (HasEuler.homotopy e hf) hx hu
  have he := HasEuler.unique (canonical_hasEuler D) h
  constructor
  · intro hfix
    have hh := HasEuler.unique hfix hf
    omega
  · intro hbc
    have ha : chi D = a := by omega
    rw [EulerFixed,ha]
    exact hf

end TorusLocalization
