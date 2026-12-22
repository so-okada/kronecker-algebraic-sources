import KroneckerBLMMRFlagOpenQuiver

/-!
# The closed incidence condition on the auxiliary quiver

The image of each extra arrow must lie in the corresponding coordinate
step. No rank condition is imposed. Restriction to the central arrows
is a continuous map in the adapted coordinates.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerRingQuiverFamilies
open KroneckerFiniteQuiverHom (Space)

abbrev StarFamily (m : ℕ) (θ : Parameter) (R : Finset Label) :=
  Family (testSource m θ) (testTarget m θ) (testDim θ R) ℂ

variable {m : ℕ} {θ : Parameter} {R : Finset Label}

def starRep (M : StarFamily m θ R) :=
  toRepresentation (testSource m θ) (testTarget m θ) (testDim θ R) M

def Aligned (M : StarFamily m θ R) : Prop :=
  ∀ (i : ↥θ.steps) (x : Space (testDim θ R (.inr i))),
    (centralEquiv R i.val.1).symm ((starRep M).arrow (.inr i) x) ∈ stepSpace R i.val.1 i.val.2

def extract (M : StarFamily m θ R) : Blocks m R R :=
  fun e j k => M (.inl e) ((part false R).equivFin k) ((part true R).equivFin j)

theorem extract_arrow (M : StarFamily m θ R) (e : Fin m) (x : Fibre R true) :
    (starRep M).arrow (.inl e) (centralEquiv R true x) =
      centralEquiv R false (arrowMap (extract M) e x) := by
  let p : ↥(part true R) ≃ Fin (size true R) := (part true R).equivFin
  let q : ↥(part false R) ≃ Fin (size false R) := (part false R).equivFin
  funext k
  change (∑ i : Fin (size true R), M (.inl e) k i * x (p.symm i)) =
    arrowMap (extract M) e x (q.symm k)
  rw [← p.sum_comp (fun i => M (.inl e) k i * x (p.symm i)), arrowMap_apply]
  apply Finset.sum_congr rfl
  intro j _
  change M (.inl e) k (p j) * x (p.symm (p j)) =
    M (.inl e) (q (q.symm k)) (p j) * x j
  rw [p.symm_apply_apply]
  exact congrArg (fun l : Fin (size false R) => M (.inl e) l (p j) * x j)
    (q.apply_symm_apply k).symm

theorem continuous_extract : Continuous (extract (m := m) (θ := θ) (R := R)) := by
  refine continuous_pi fun e => continuous_pi fun j => continuous_pi fun k => ?_
  have h : Continuous (fun M : StarFamily m θ R => M (.inl e)) := continuous_apply _
  exact h.matrix_elem ((part false R).equivFin k) ((part true R).equivFin j)

theorem isClosed_aligned : IsClosed {M : StarFamily m θ R | Aligned M} := by
  have he : {M : StarFamily m θ R | Aligned M} =
      ⋂ (i : ↥θ.steps) (x : Space (testDim θ R (.inr i))),
        {M : StarFamily m θ R | (centralEquiv R i.val.1).symm
          ((starRep M).arrow (.inr i) x) ∈ stepSpace R i.val.1 i.val.2} := by
    ext M
    simp only [Aligned, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun x => ?_
  have hm : Continuous (fun M : StarFamily m θ R => M (.inr i)) := continuous_apply _
  have hv : Continuous (fun M : StarFamily m θ R => (starRep M).arrow (.inr i) x) :=
    hm.matrix_mulVec continuous_const
  exact (stepSpace R i.val.1 i.val.2).isClosed_of_finiteDimensional.preimage
    ((centralEquiv R i.val.1).symm.toLinearMap.continuous_of_finiteDimensional.comp hv)

end BLMMRPrimitive.Flags
end
