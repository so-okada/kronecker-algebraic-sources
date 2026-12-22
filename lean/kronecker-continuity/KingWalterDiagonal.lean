import KroneckerCanonicalTitsNecessary
import KroneckerScopedModuli

/-! The two-term complex of King and Walter on pairs of stable representations.
The kernel detects equality of points in the presented moduli space. At a
diagonal pair, evaluation on the identity gives the normal quotient map.

See King–Walter (1995), §3, p. 185 for the quiver complex.
The Lean proof comes from the experiment described in ../REINEKE.md. -/
noncomputable section
set_option autoImplicit false

namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom
open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerScopedModuli KroneckerApplicationScope
attribute [local instance] Classical.propDecidable

variable {V A : Type} {s t : A → V} {d : V → ℕ} {θ : V → ℤ}
  {R S : Representation s t d}

def isoKernelVector (e : Iso R S) : LinearMap.ker (commutation R S) :=
  ⟨fun v => (e.map v).toLinearMap,
    (commutation_zero_iff R S _).mpr e.commutes⟩

theorem isoKernelVector_ne_zero (e : Iso R S) (hv : ∃ v, 0 < d v) :
    isoKernelVector e ≠ 0 := by
  intro h
  apply identity_family_ne_zero hv
  funext v
  apply LinearMap.ext
  intro x
  apply (e.map v).injective
  change e.map v x = e.map v 0
  rw [map_zero]
  exact congrArg (fun f : LinearMap.ker (commutation R S) => f.val v x) h

theorem stable_pair_kernel_line [Fintype V] (hR : Stable θ R) (hv : ∃ v, 0 < d v)
    (e : Iso R S) : finrank ℂ (LinearMap.ker (commutation R S)) = 1 := by
  apply (finrank_eq_one_iff_of_ne_zero' (isoKernelVector e)
    (isoKernelVector_ne_zero e hv)).mpr
  intro f
  let g : Morphism R R :=
    { map := fun v => (e.map v).symm.toLinearMap.comp (f.val v)
      commutes := by
        intro a x
        have hf := (commutation_zero_iff R S f.val).mp f.property a x
        exact (congrArg (e.map (t a)).symm hf).trans (e.symm.commutes a (f.val (s a) x)) }
  obtain ⟨c, hc⟩ := stable_endomorphism_scalar hR hv g
  refine ⟨c, Subtype.ext ?_⟩
  funext v
  apply LinearMap.ext
  intro x
  change c • e.map v x = f.val v x
  apply (e.map v).symm.injective
  rw [map_smul, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun (hc v) x).symm

theorem stable_pair_kernel_zero [Fintype V] (hR : Stable θ R) (hS : Stable θ S)
    (hne : ¬ Nonempty (Iso R S)) : LinearMap.ker (commutation R S) = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  by_contra h
  exact hne ⟨stableIso hR hS ⟨f, (commutation_zero_iff R S f).mp hf⟩ h⟩

abbrev Representatives (D : Datum) := StableFamily D.source D.target D.dimension D.weight

abbrev pairMap (D : Datum) (M N : Representatives D) :=
  commutation (toRepresentation D.source D.target D.dimension M.val)
    (toRepresentation D.source D.target D.dimension N.val)

/-- This locus is the actual diagonal of every presentation of the stable quotient. -/
theorem diagonal_kernel (D : Datum) {Y : TopCat.{0}} (P : Presentation D Y) (hd : Nonzero D)
    (M N : Representatives D) :
    finrank ℂ (LinearMap.ker (pairMap D M N)) =
      if P.project M = P.project N then 1 else 0 := by
  have he := (P.fibers M N).trans
    (complex_orbit_iff_iso D.source D.target D.dimension M.val N.val)
  split
  · rename_i h
    have hv : ∃ v, 0 < D.dimension v := by
      by_contra! hz
      exact hd (funext fun v => Nat.eq_zero_of_le_zero (hz v))
    exact stable_pair_kernel_line M.property hv (Classical.choice (he.mp h))
  · rename_i h
    unfold pairMap
    rw [stable_pair_kernel_zero M.property N.property (mt he.mpr h)]
    simp

/-- Write the dimension formula additively so it also covers the rigid case. -/
theorem diagonal_cokernel (D : Datum) {Y : TopCat.{0}} (P : Presentation D Y) (hd : Nonzero D)
    (M N : Representatives D) :
    finrank ℂ (ArrowHom D.source D.target D.dimension ⧸ LinearMap.range (pairMap D M N)) +
      (∑ v, D.dimension v * D.dimension v) =
      (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) +
        if P.project M = P.project N then 1 else 0 := by
  have hk := (pairMap D M N).finrank_range_add_finrank_ker
  have hq := (LinearMap.range (pairMap D M N)).finrank_quotient_add_finrank
  rw [diagonal_kernel D P hd M N, vertexHom_dimension] at hk
  rw [arrowHom_dimension] at hq
  omega

def vary (R : Representation s t d) (u : ArrowHom s t d) : Representation s t d :=
  ⟨R.arrow + u⟩

theorem evaluate_identity (R : Representation s t d) (u v : ArrowHom s t d) :
    commutation (vary R u) (vary R v) (fun _ => LinearMap.id) = u - v := by
  funext a
  apply LinearMap.ext
  intro x
  simp [KroneckerFiniteQuiverHom.commutation, vary]

def normalDifference (R : Representation s t d) :
    (ArrowHom s t d × ArrowHom s t d) →ₗ[ℂ]
      (ArrowHom s t d ⧸ LinearMap.range (commutation R R)) :=
  (LinearMap.range (commutation R R)).mkQ.comp
    (LinearMap.fst ℂ _ _ - LinearMap.snd ℂ _ _)

theorem normalDifference_surjective (R : Representation s t d) :
    Function.Surjective (normalDifference R) := by
  intro x
  obtain ⟨u, rfl⟩ := (LinearMap.range (commutation R R)).mkQ_surjective x
  exact ⟨(u, 0), by simp [normalDifference]⟩

theorem normalDifference_zero_iff (R : Representation s t d) (u v : ArrowHom s t d) :
    normalDifference R (u,v) = 0 ↔ ∃ f : VertexHom d, commutation R R f = u - v := by
  change (LinearMap.range (commutation R R)).mkQ (u - v) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

end KingWalterExperiment
