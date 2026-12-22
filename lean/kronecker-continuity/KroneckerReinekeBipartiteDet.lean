import KroneckerReinekeBipartiteSum

/-! The determinant on a direct sum with unequal block sizes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {m : ℕ}

def splitHead (d : Dim (m+1)) :
    Blocks d ≃ₗ[ℂ] Space (d 0) × Blocks (fun i : Fin m => d i.succ) where
  toFun x := (x 0,fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by
    funext i
    cases i using Fin.cases <;> simp
  right_inv x := by
    apply Prod.ext
    · simp
    · funext i
      simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def along {d : Dim m} (f : ∀ i, Module.End ℂ (Space (d i))) : Module.End ℂ (Blocks d) where
  toFun x i := f i (x i)
  map_add' x y := by funext i; exact map_add (f i) _ _
  map_smul' c x := by funext i; exact map_smul (f i) _ _

theorem det_along (d : Dim m) (f : ∀ i, Module.End ℂ (Space (d i))) :
    LinearMap.det (along (d := d) f) = ∏ i, LinearMap.det (f i) := by
  induction m with
  | zero =>
    have he : along (d := d) f = 1 := by
      apply LinearMap.ext
      intro x
      funext i
      exact Fin.elim0 i
    rw [he,map_one,Fintype.prod_empty]
  | succ m ih =>
    let t : Dim m := fun i => d i.succ
    let g : ∀ i, Module.End ℂ (Space (t i)) := fun i => f i.succ
    have he : (splitHead d).toLinearMap.comp
        ((along (d := d) f).comp (splitHead d).symm.toLinearMap) =
        (f 0).prodMap (along (d := t) g) := by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · rfl
      · funext i
        change f i.succ ((Fin.cons (α := fun i => Space (d i)) x.1 x.2) i.succ) = f i.succ (x.2 i)
        rw [Fin.cons_succ]
    rw [← LinearMap.det_conj (along (d := d) f) (splitHead d),he,
      LinearMap.det_prodMap,ih t g,Fin.prod_univ_succ]

variable {I : Type} [Fintype I]
attribute [local instance] Classical.decEq

def reorder (d : I → ℕ) (e : Fin m ≃ I) : Blocks d ≃ₗ[ℂ] Blocks (d ∘ e) := by
  let f : Blocks d →ₗ[ℂ] Blocks (d ∘ e) :=
    { toFun := fun x i => x (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  have hd : finrank ℂ (Blocks d) = finrank ℂ (Blocks (d ∘ e)) := by
    unfold Blocks
    rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype ℂ (ι := Fin m)]
    exact (Equiv.sum_comp e (fun i => finrank ℂ (Space (d i)))).symm
  exact LinearEquiv.ofBijective f ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def blocksEquiv (d : I → ℕ) (f : ∀ i, Space (d i) ≃ₗ[ℂ] Space (d i)) :
    Space (total d) ≃ₗ[ℂ] Space (total d) :=
  (join d).symm.trans ((LinearEquiv.piCongrRight f).trans (join d))

theorem cut_blocks (d : I → ℕ) (f : ∀ i, Space (d i) ≃ₗ[ℂ] Space (d i))
    (x : Space (total d)) (i : I) :
    cut d i (blocksEquiv d f x) = f i (cut d i x) := by
  unfold blocksEquiv
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,cut_join]
  rfl

theorem blocks_put (d : I → ℕ) (f : ∀ i, Space (d i) ≃ₗ[ℂ] Space (d i))
    (i : I) (x : Space (d i)) :
    blocksEquiv d f (put d i x) = put d i (f i x) := by
  apply ext_cut d
  intro j
  rw [cut_blocks]
  by_cases h : j = i
  · subst j
    rw [cut_put,cut_put]
  · rw [cut_put_ne d h,cut_put_ne d h,map_zero]

theorem det_blocks (d : I → ℕ) (f : ∀ i, Space (d i) ≃ₗ[ℂ] Space (d i)) :
    LinearMap.det (blocksEquiv d f).toLinearMap = ∏ i, LinearMap.det (f i).toLinearMap :=
  by
    let e := (Fintype.equivFin I).symm
    let L := (LinearEquiv.piCongrRight f).toLinearMap
    have he : (reorder d e).toLinearMap.comp (L.comp (reorder d e).symm.toLinearMap) =
        along (d := d ∘ e) (fun i => (f (e i)).toLinearMap) := by
      apply LinearMap.ext
      intro x
      funext i
      exact congrArg (f (e i)) (congrFun ((reorder d e).apply_symm_apply x) i)
    refine (LinearMap.det_conj L (join d)).trans ?_
    rw [← LinearMap.det_conj L (reorder d e),he,det_along]
    exact Equiv.prod_comp e (fun i => LinearMap.det (f i).toLinearMap)
end Reineke.Bipartite
