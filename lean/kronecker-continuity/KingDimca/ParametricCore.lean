import OrbitCore

/-!
# The core in families

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set MvPolynomial
variable {σ τ : Type} [Fintype σ]

theorem parametricCore {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    (f : σ → τ) (p q : MvPolynomial τ ℝ) :
    TauCeti.IsSemialgebraic {x : τ → ℝ | x ∘ f ∈ compactCore S (eval x p) (eval x q)} := by
  have hd := TauCeti.isSemialgebraic_setOf_dist_eval_lt
    (fun i => (X (Sum.inl (f i)) : MvPolynomial (τ ⊕ σ) ℝ))
    (fun i => X (Sum.inr i)) (rename Sum.inl q)
  have h := ((hS.preimage_comp Sum.inr).union hd.compl).setOf_forall_sumElim
  have hb := TauCeti.isSemialgebraic_setOf_dist_eval_le
    (fun i => X (f i)) (fun _ => C 0) p
  convert hb.inter h using 1
  ext x
  simp [compactCore, eval_rename, Function.comp_def, or_iff_not_imp_left, ← Pi.zero_def]

def relationFiber (R : Set (σ ⊕ σ → ℝ)) (x : σ → ℝ) : Set (σ → ℝ) :=
  {z | Sum.elim x z ∈ R}

def reducedRelation (S : Set (σ → ℝ)) (R : Set (σ ⊕ σ → ℝ)) : Set (σ ⊕ σ → ℝ) :=
  {w | w ∈ R ∧ w ∘ Sum.inr ∈ orbitCore S (relationFiber R (w ∘ Sum.inl))}

theorem reducedRelation_semi {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    {R : Set (σ ⊕ σ → ℝ)} (hR : TauCeti.IsSemialgebraic R) :
    TauCeti.IsSemialgebraic (reducedRelation S R) := by
  let T := ((σ ⊕ σ) ⊕ Bool) ⊕ σ
  let a : T := Sum.inl (Sum.inr false)
  let b : T := Sum.inl (Sum.inr true)
  let f : σ ⊕ σ → T := Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) Sum.inr
  let g : σ → T := fun i => Sum.inl (Sum.inl (Sum.inr i))
  have h1 := TauCeti.isSemialgebraic_eval_nonneg (R := ℝ) (X a - 1)
  have h2 := TauCeti.isSemialgebraic_eval_eq_zero (R := ℝ) (X a * X b - 1)
  have hp := parametricCore hS (Sum.inr : σ → T) (X a) (X b)
  have hq := parametricCore hS g (X a + 1) (X b * C (2 : ℝ)⁻¹)
  have hu := (((h1.inter (h2.inter ((hR.preimage_comp f).inter hp))).compl.union
    hq).setOf_forall_sumElim).setOf_forall_sumElim
  convert hR.inter hu using 1
  ext w
  have heq (v : Bool → ℝ) (z : σ → ℝ) :
      (fun i => Sum.elim (Sum.elim w v) z (f i)) = Sum.elim (w ∘ Sum.inl) z := by
    funext i
    cases i <;> rfl
  simp only [reducedRelation, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff,
    mem_preimage, map_sub, map_mul, map_add, map_one, eval_X, eval_C, sub_nonneg,
    sub_eq_zero, or_iff_not_imp_left, not_not, Function.comp_def, heq, ← div_eq_mul_inv]
  apply and_congr_right
  intro _
  constructor
  · intro h v z hz
    exact h (v false) (v true) ⟨hz.1, hz.2.1, z, hz.2.2⟩
  · intro h r e hr
    obtain ⟨z, hz⟩ := hr.2.2
    exact h (fun i => if i then e else r) z ⟨hr.1, hr.2.1, hz⟩
end KingDimcaExperiment
#print axioms KingDimcaExperiment.parametricCore
#print axioms KingDimcaExperiment.reducedRelation_semi
