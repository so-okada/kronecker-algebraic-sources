import KroneckerBLMMRFlagStarModel
import KroneckerBLMMRFlagStarWeight

/-!
# Recovering weak stability from an aligned star

Pull back an invariant pair through each arrow from a step vertex.
The domain has the dimension of the prescribed step and the image
lies in that step. Rank-nullity after quotienting the step by its
intersection with the central subspace gives the required lower bound
on the pullback dimension, even when the arrow has a kernel.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module
open KroneckerFiniteQuiverHom (Space Subrep)

private theorem leg_inverse_rank {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (f : E →ₗ[ℂ] F) (U P : Submodule ℂ F) (hf : ∀ x, f x ∈ P)
    (hd : finrank ℂ E = finrank ℂ P) :
    finrank ℂ (U ⊓ P : Submodule ℂ F) ≤ finrank ℂ (U.comap f) := by
  let W := U.comap P.subtype
  let j : (U ⊓ P : Submodule ℂ F) →ₗ[ℂ] W :=
    { toFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    exact congrArg (fun z : W => z.val.val) he
  let g : E →ₗ[ℂ] P :=
    { toFun := fun x => ⟨f x,hf x⟩
      map_add' := fun x y => Subtype.ext (map_add f x y)
      map_smul' := fun a x => Subtype.ext (map_smul f a x) }
  let q := W.mkQ.comp g
  have hk : LinearMap.ker q ≤ U.comap f := by
    intro x hx
    change W.mkQ (g x) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact hx
  have hi := LinearMap.finrank_le_finrank_of_injective hj
  have hw := W.finrank_quotient_add_finrank
  have hq := q.finrank_range_add_finrank_ker
  have hr := (LinearMap.range q).finrank_le
  have hs := Submodule.finrank_mono hk
  omega

theorem aligned_weak {m : ℕ} {θ : Parameter} {R : Finset Label}
    {M : StarFamily m θ R} (ha : Aligned M)
    (hs : ∀ W : Subrep (starRep M), KroneckerFiniteQuiverHom.weight (starWeight θ) W ≤ 0)
    (U : Spaces R) (hi : Invariant (extract M) U) : θ.wt U ≤ 0 := by
  let f (i : ↥θ.steps) : Space (testDim θ R (.inr i)) →ₗ[ℂ] Fibre R i.val.1 :=
    (centralEquiv R i.val.1).symm.toLinearMap.comp ((starRep M).arrow (.inr i))
  let P : ∀ v : TestVertex θ, Submodule ℂ (Space (testDim θ R v)) := fun
    | .inl t => (U t).map (centralEquiv R t).toLinearMap
    | .inr i => (U i.val.1).comap (f i)
  let W : Subrep (starRep M) := ⟨P, by
    rintro (e | i) x hx
    · change x ∈ (U true).map (centralEquiv R true).toLinearMap at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨arrowMap (extract M) e y, hi e y hy, (extract_arrow M e y).symm⟩
    · exact ⟨f i x, hx, (centralEquiv R i.val.1).apply_symm_apply _⟩⟩
  have hw := hs W
  change (∑ v, starWeight θ v * (finrank ℂ (P v) : ℤ)) ≤ 0 at hw
  rw [← profile_weight θ U]
  refine le_trans ?_ hw
  apply Finset.sum_le_sum
  rintro (t | i) _
  · have he : finrank ℂ (P (.inl t)) = profile θ U (.inl t) :=
      (centralEquiv R t).finrank_map_eq (U t)
    exact le_of_eq (by rw [he])
  · have hd : finrank ℂ (Space (testDim θ R (.inr i))) =
        finrank ℂ (stepSpace R i.val.1 i.val.2) :=
      (stepEquiv R i.val.1 i.val.2).symm.finrank_eq
    have he : profile θ U (.inr i) ≤ finrank ℂ (P (.inr i)) :=
      leg_inverse_rank (f i) (U i.val.1) (stepSpace R i.val.1 i.val.2) (ha i) hd
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (θ.nonneg i.val i.property)

end BLMMRPrimitive.Flags
