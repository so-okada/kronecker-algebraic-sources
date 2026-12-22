import KroneckerBLMMRFlagEndpoint
import KroneckerBLMMRFlagInduced
import KroneckerReflectionPairStability

/-!
# Central stability in the canonical Kronecker coordinates

Choose coordinates once on each arm. The true arm is the source and
the false arm is the sink. The change of coordinates takes invariant
pairs to invariant pairs and preserves both dimensions in the King weight.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module KroneckerReflectionPairModel
open KroneckerFiniteQuiverHom (Space)

variable {m : ℕ} {R : Finset Label}

def centralEquiv (R : Finset Label) (t : Bool) : Fibre R t ≃ₗ[ℂ] Space (size t R) :=
  let e : ↥(part t R) ≃ Fin (size t R) := (part t R).equivFin
  { toFun := fun x j => x (e.symm j)
    invFun := fun y i => y (e i)
    left_inv := by
      intro x
      funext i
      exact congrArg x (e.symm_apply_apply i)
    right_inv := by
      intro y
      funext j
      exact congrArg y (e.apply_symm_apply j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def centralPair (A : Blocks m R R) : PairRep m (size true R) (size false R) :=
  fun i => (centralEquiv R false).toLinearMap.comp
    ((arrowMap A i).comp (centralEquiv R true).symm.toLinearMap)

theorem centralPair_apply (A : Blocks m R R) (i : Fin m) (x : Fibre R true) :
    centralPair A i (centralEquiv R true x) = centralEquiv R false (arrowMap A i x) := by
  change centralEquiv R false
    (arrowMap A i ((centralEquiv R true).symm (centralEquiv R true x))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem rank_pull (R : Finset Label) (t : Bool) (U : Submodule ℂ (Space (size t R))) :
    finrank ℂ (U.comap (centralEquiv R t).toLinearMap) = finrank ℂ U := by
  have h := (centralEquiv R t).finrank_map_eq (U.comap (centralEquiv R t).toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective (f := (centralEquiv R t).toLinearMap)
    (centralEquiv R t).surjective] at h
  exact h.symm

theorem central_stable_iff (A : Blocks m R R) :
    CentralStable A ↔ KroneckerFiniteQuiverHom.Stable
      (KroneckerCanonicalKroneckerModuli.character (size true R) (size false R))
      (KroneckerReflectionPairModel.toRepresentation (centralPair A)) := by
  rw [KroneckerReflectionPairStability.stable_iff]
  constructor
  · intro h U W hi hn hp
    let V : Spaces R := fun
      | true => U.comap (centralEquiv R true).toLinearMap
      | false => W.comap (centralEquiv R false).toLinearMap
    have ht : finrank ℂ (V true) = finrank ℂ U := rank_pull R true U
    have hf : finrank ℂ (V false) = finrank ℂ W := rank_pull R false W
    have hv : Invariant A V := by
      intro i x hx
      change centralEquiv R false (arrowMap A i x) ∈ W
      rw [← centralPair_apply]
      exact hi i (centralEquiv R true x) hx
    have h₀ : V ≠ ⊥ := by
      intro he
      rw [← ht, ← hf, he] at hn
      simp at hn
    have h₁ : V ≠ ⊤ := by
      intro he
      rw [← ht, ← hf, he] at hp
      simp [Fibre, size] at hp
    have hs := h V hv h₀ h₁
    rwa [slopeNumerator, ht, hf] at hs
  · intro h U hi hn hp
    have hv : PairInvariant (centralPair A)
        ((U true).map (centralEquiv R true).toLinearMap)
        ((U false).map (centralEquiv R false).toLinearMap) := by
      intro i x hx
      obtain ⟨v, hv, he⟩ := hx
      change centralEquiv R true v = x at he
      rw [← he, centralPair_apply]
      exact ⟨arrowMap A i v, hi i v hv, rfl⟩
    have hs := h _ _ hv
    rw [(centralEquiv R true).finrank_map_eq, (centralEquiv R false).finrank_map_eq] at hs
    have h₀ := Finset.card_pos.mpr (jumps_nonempty hn)
    have h₁ := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨jumps_subset U, jumps_proper hp⟩)
    rw [card_eq_sizes (jumps U), size_jumps, size_jumps] at h₀ h₁
    rw [card_eq_sizes R] at h₁
    exact hs (by omega) (by omega)

end BLMMRPrimitive.Flags
end
