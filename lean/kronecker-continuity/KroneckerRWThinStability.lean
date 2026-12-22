import KroneckerRWThinPartitions

/-! The representation with every supported arrow nonzero is stable for
thin bipartite dimensions on both sides. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerFiniteEnumerationSourceSplit KroneckerFiniteQuiverHom Module
attribute [local instance] Classical.decEq Classical.propDecidable
variable {m a b : ℕ} (P : OrderedPartition m a) (Q : OrderedPartition m b)

def ones (u v : ℕ) : Space u →ₗ[ℂ] Space v :=
  if h : 0 < u then
    { toFun := fun x _ => x ⟨0,h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

def thinRep : Representation (bipartiteDatum P Q).source (bipartiteDatum P Q).target
    (bipartiteDatum P Q).dimension where
  arrow e := ones (Q.val e.2).val (P.val e.1).val

theorem reaches_all {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1)
    (U : Submodule ℂ (Space u)) (W : Submodule ℂ (Space v)) (hn : U ≠ ⊥)
    (h : ∀ x ∈ U, ones u v x ∈ W) : W = ⊤ := by
  obtain ⟨x,hx,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hp : 0 < u := by
    by_contra! he
    apply h₀
    funext i
    exact Fin.elim0 ((Nat.eq_zero_of_le_zero he) ▸ i)
  let k : Fin u := ⟨0,hp⟩
  have hn' : x k ≠ 0 := by
    intro he
    apply h₀
    funext i
    exact (congrArg x (show i = k by apply Fin.ext; omega)).trans he
  apply top_unique
  intro y _
  by_cases hpos : 0 < v
  · let j : Fin v := ⟨0,hpos⟩
    have he : (y j / x k) • ones u v x = y := by
      funext i
      rw [ones,dite_eq_left hp]
      change (y j / x k) * x k = y i
      rw [div_mul_cancel₀ _ hn', show i = j by apply Fin.ext; omega]
    rw [← he]
    exact W.smul_mem (y j / x k) (h x hx)
  · have he : y = 0 := by
      funext i
      exact Fin.elim0 ((show v = 0 by omega) ▸ i)
    rw [he]
    exact W.zero_mem

theorem thin_stable (ha : 0 < a) (hb : 0 < b) (hP : Thin P) (hQ : Thin Q) :
    Stable (bipartiteDatum P Q).weight (thinRep P Q) := by
  refine ⟨bipartite_balanced P Q,?_⟩
  intro U hn hp
  let t := ∑ i : Fin m, finrank ℂ (U.space (.inl i))
  let s := ∑ j : Fin m, finrank ℂ (U.space (.inr j))
  have hu : size U = t+s := Fintype.sum_sum_type (fun v : Fin m ⊕ Fin m => finrank ℂ (U.space v))
  have ht : (∑ v, (bipartiteDatum P Q).dimension v) = a+b := by
    change (∑ v : Fin m ⊕ Fin m, _ ) = _
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) P.property Q.property
  rw [hu] at hn
  rw [hu,ht] at hp
  have he : weight (bipartiteDatum P Q).weight U = -(b : ℤ)*t + (a : ℤ)*s := by
    unfold weight
    change (∑ v : Fin m ⊕ Fin m, _ ) = _
    rw [Fintype.sum_sum_type]
    simp only [bipartiteDatum,Sum.elim_inl,Sum.elim_inr,t,s,Nat.cast_sum,Finset.mul_sum]
  rw [he]
  by_cases Hz : ∀ j : Fin m, U.space (.inr j) = ⊥
  · have hs : s = 0 := by simp [s,Hz]
    have ht' : 0 < t := by omega
    rw [hs,Nat.cast_zero,mul_zero,add_zero,neg_mul]
    exact neg_neg_of_pos (mul_pos (by exact_mod_cast hb) (by exact_mod_cast ht'))
  · push Not at Hz
    obtain ⟨j,hj⟩ := Hz
    have hfull (i : Fin m) : U.space (.inl i) = ⊤ :=
      reaches_all (hQ j) (hP i) (U.space (.inr j)) (U.space (.inl i)) hj (U.invariant (i,j))
    have heq : t = a := by
      refine Eq.trans ?_ P.property
      apply Finset.sum_congr rfl
      intro i _
      rw [hfull,finrank_top]
      change finrank ℂ (Space (P.val i).val) = _
      simp [Space]
    have hsb : (s : ℤ) < b := by omega
    rw [heq]
    nlinarith only [mul_lt_mul_of_pos_left hsb (show (0 : ℤ) < a by exact_mod_cast ha)]

end TorusLocalization
