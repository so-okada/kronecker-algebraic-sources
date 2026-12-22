import KroneckerBLMMRFlagExtensions
import KroneckerBLMMRFlagStability

/-!
# A single crossing from its two changed loci

The open stratum is assigned one common compactly supported Euler number.
For each direction the other contribution is the dimension of a quotient
of actual complex matrix spaces times the Euler number of the base.
The hypotheses giving these Euler decompositions require geometric proofs.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {S T : Finset Label} {θ : Parameter}
  {A : Blocks m S S} {C : Blocks m T T}

/-- Equation (7) for a nonempty base, conditional on the two projective
bundle calculations. No equality between the two extension ranks is assumed. -/
theorem jump_of_projective_loci (r s : ℕ)
    (hA : θ.Stable A) (hC : θ.Stable C) (hd : ¬ ∀ t, size t S = size t T)
    (before after common x y : ℤ)
    (hp : after = common + (finrank ℂ (ExtensionSpace A C) : ℤ) * x * y)
    (hn : before = common + (finrank ℂ (ExtensionSpace C A) : ℤ) * x * y) :
    after = before - (kronecker m r s).skew S T * x * y := by
  have hd' : ¬ ∀ t, size t T = size t S := fun h => hd (fun t => (h t).symm)
  rw [hp, hn,
    extension_dim_of_injective A C r s (stable_coboundary_injective hA hC hd),
    extension_dim_of_injective C A r s (stable_coboundary_injective hC hA hd'),
    Form.skew]
  ring

/-- The numerical obligations supplied by a single wall. If the base
is empty, one factor has Euler number zero and both changed loci are
empty. The converse implication about vanishing Euler numbers is not used. -/
def LocalLoci (m : ℕ) (S T : Finset Label) (before after x y : ℤ) : Prop :=
  (x * y = 0 ∧ after = before) ∨
    ∃ (θ : Parameter) (A : Blocks m S S) (C : Blocks m T T) (common : ℤ),
      θ.Stable A ∧ θ.Stable C ∧
      after = common + (finrank ℂ (ExtensionSpace A C) : ℤ) * x * y ∧
      before = common + (finrank ℂ (ExtensionSpace C A) : ℤ) * x * y

/-- Insert the crossing into a word. Coefficients on either side of
the three adjacent factors have to be unchanged. -/
theorem cross_of_loci (m r s : ℕ) (x y : Vec Label) (p q : List (Finset Label))
    (h : Disjoint S T) (hs : S.Nonempty) (ht : T.Nonempty)
    (hd : ¬ ∀ t, size t S = size t T)
    (he : ∀ R, R ≠ S ∪ T → y R = x R)
    (hp : S ∪ T ∉ p) (hq : S ∪ T ∉ q)
    (hc : LocalLoci m S T (x (S ∪ T)) (y (S ∪ T)) (x S) (x T)) :
    (kronecker m r s).Sweep x ((p ++ [S ∪ T, T, S]) ++ q)
      y ((p ++ [S ∪ T, S, T]) ++ q) := by
  have hS : S ≠ S ∪ T := by
    obtain ⟨i, hi⟩ := ht
    intro e
    have hi' : i ∈ S ∪ T := Finset.mem_union.mpr (.inr hi)
    rw [← e] at hi'
    exact Finset.disjoint_left.mp h hi' hi
  have hT : T ≠ S ∪ T := by
    obtain ⟨i, hi⟩ := hs
    intro e
    have hi' : i ∈ S ∪ T := Finset.mem_union.mpr (.inl hi)
    rw [← e] at hi'
    exact Finset.disjoint_left.mp h hi hi'
  have jump : y (S ∪ T) = x (S ∪ T) - (kronecker m r s).skew S T * x S * x T := by
    rcases hc with ⟨hz, hsame⟩ | ⟨θ, A, C, common, hA, hC, hplus, hminus⟩
    · rw [hsame, mul_assoc, hz, mul_zero, sub_zero]
    · exact jump_of_projective_loci r s hA hC hd _ _ common _ _ hplus hminus
  have localMove : (kronecker m r s).Sweep x [S ∪ T, T, S] y [S ∪ T, S, T] :=
    .cross h hs ht (he S hS) (he T hT) jump
  refine localMove.context p q ?_ ?_
  · intro R hr
    exact (he R (fun e => hp (e ▸ hr))).symm
  · intro R hr
    exact (he R (fun e => hq (e ▸ hr))).symm

end BLMMRPrimitive.Flags
end
