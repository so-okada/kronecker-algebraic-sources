import KroneckerReinekeTailAvoidance

/-! Constrained coefficients for a Kronecker block matrix. The first
a slots kill the coordinate frame for N. A second vector killed by all
these rows at M would give a morphism from N to M.

This step enters the separation of stable Kronecker orbits in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Incidence
open Module Set KroneckerFiniteQuiverHom KroneckerReflectionPairModel

variable {m a b t n : ℕ}

abbrev Row (m a t : ℕ) := Slots a t → Fin m → ℂ

def action (M : PairRep m a b) (v : Input a t) : Row m a t →ₗ[ℂ] Space b where
  toFun w := ∑ i, ∑ j, w i j • M j (v i)
  map_add' w u := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z w := by simp [smul_smul, Finset.smul_sum]

def unitRow (i : Slots a t) (j : Fin m) : Row m a t :=
  Pi.single i (Pi.single j 1)

theorem action_unit (M : PairRep m a b) (v : Input a t) (i : Slots a t) (j : Fin m) :
    action M v (unitRow i j) = M j (v i) := by
  change (∑ k, ∑ l, unitRow i j k l • M l (v k)) = _
  rw [Finset.sum_eq_single i]
  · simp [unitRow, Pi.single_apply, ite_smul]
  · intro k _ hk
    simp [unitRow, Pi.single_eq_of_ne hk]
  · simp

def frame (a t : ℕ) : Input a t := Sum.elim (fun i => Pi.single i 1) 0

theorem frame_ne (ha : 0 < a) : frame a t ≠ 0 := by
  intro h
  let i : Fin a := ⟨0,ha⟩
  have he := congrFun (congrFun h (.inl i)) i
  simp [frame] at he

def rows (N : PairRep m a b) (t : ℕ) :=
  LinearMap.ker (action N (frame a t))

def system (M N : PairRep m a b) (t : ℕ) :
    Input a t →L[ℂ] rows N t →L[ℂ] Space b :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ((action M v).comp (rows N t).subtype).toContinuousLinearMap
      map_add' := by
        intro v u
        ext w : 1
        change (∑ i, ∑ j, w.val i j • M j ((v + u) i)) =
          (∑ i, ∑ j, w.val i j • M j (v i)) + ∑ i, ∑ j, w.val i j • M j (u i)
        simp [smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z v
        ext w : 1
        change (∑ i, ∑ j, w.val i j • M j ((z • v) i)) =
          z • ∑ i, ∑ j, w.val i j • M j (v i)
        simp [Finset.smul_sum, smul_comm z] }

def Unlinked (N M : PairRep m a b) : Prop :=
  ∀ (f : Space a →ₗ[ℂ] Space a) (g : Space b →ₗ[ℂ] Space b),
    (∀ j x, g (N j x) = M j (f x)) → f = 0

theorem factors {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p q : E →ₗ[ℂ] F) (h : ∀ w, p w = 0 → q w = 0) :
    ∃ g : F →ₗ[ℂ] F, ∀ w, g (p w) = q w := by
  obtain ⟨j,hj⟩ := partialInverse p
  refine ⟨q.comp j, fun w => ?_⟩
  have he := h (j (p w) - w) (by rw [map_sub,hj,sub_self])
  exact sub_eq_zero.mp ((map_sub q _ _).symm.trans he)

theorem no_common_kernel (M N : PairRep m a b) (hu : Unlinked N M)
    (v : Input a t) (hv : ∀ w, system M N t v w = 0)
    (ht : ∀ i, v (.inr i) = 0) : v = 0 := by
  obtain ⟨g,hg⟩ := factors (action N (frame a t)) (action M v)
    (fun w hw => hv ⟨w,hw⟩)
  let e := Pi.basisFun ℂ (Fin a)
  let f := e.constr ℂ (fun i => v (.inl i))
  have hf (i : Fin a) : f (e i) = v (.inl i) := by simp [f]
  have hz : f = 0 := by
    apply hu f g
    intro j
    have he : g.comp (N j) = (M j).comp f := by
      apply e.ext
      intro i
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hf]
      have him := hg (unitRow (.inl i) j)
      rw [action_unit,action_unit] at him
      simpa [frame,e,Pi.basisFun_apply] using him
    exact LinearMap.congr_fun he
  funext i
  cases i with
  | inl i => rw [← hf,hz]; rfl
  | inr i => exact ht i

theorem invariant_pair (M N : PairRep m a b) (v : Input a t) :
    PairInvariant M (tailSpan v) (LinearMap.range (system M N t v).toLinearMap) := by
  intro j x hx
  let W := LinearMap.range (system M N t v).toLinearMap
  suffices tailSpan v ≤ W.comap (M j) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hw : unitRow (.inr i) j ∈ rows N t := by
    change action N (frame a t) (unitRow (.inr i) j) = 0
    rw [action_unit]
    exact map_zero _
  exact ⟨⟨_,hw⟩,action_unit M v (.inr i) j⟩

theorem strict_bound (M N : PairRep m a b) (hs : PairStable M)
    (hu : Unlinked N M) (v : Input a t) (hv : v ≠ 0) (hr : rank (system M N t v) ≠ b) :
    b * finrank ℂ (tailSpan v) < a * rank (system M N t v) := by
  let W := LinearMap.range (system M N t v).toLinearMap
  have hW : finrank ℂ W ≤ b := by simpa [Space] using W.finrank_le
  have hU : finrank ℂ (tailSpan v) ≤ a := by simpa [Space] using (tailSpan v).finrank_le
  change finrank ℂ W ≠ b at hr
  have hp : 0 < finrank ℂ (tailSpan v) + finrank ℂ W := by
    by_contra! hn
    have hu0 : tailSpan v = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hw0 : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply hv
    apply no_common_kernel M N hu v
    · intro w
      have hw : system M N t v w ∈ W := ⟨w,rfl⟩
      rwa [hw0,Submodule.mem_bot] at hw
    · intro i
      have hi : v (.inr i) ∈ tailSpan v := Submodule.subset_span ⟨i,rfl⟩
      rwa [hu0,Submodule.mem_bot] at hi
  have hw := hs _ W (invariant_pair M N v) hp (by omega)
  exact_mod_cast sub_neg.mp hw

theorem exists_rows (M N : PairRep m a b) (hs : PairStable M) (hu : Unlinked N M)
    (hn : 2*a*a < n) (ht : a+t = n*b) :
    ∃ w : Fin (n*a) → Row m a t,
      (∀ i, action N (frame a t) (w i) = 0) ∧
      ∀ v, (∀ i, action M v (w i) = 0) → v = 0 := by
  obtain ⟨w,hw⟩ := avoiding_rows (system M N t) hn ht (strict_bound M N hs hu)
  exact ⟨fun i => (w i).val, fun i => (w i).property, hw⟩

end Reineke.Incidence
