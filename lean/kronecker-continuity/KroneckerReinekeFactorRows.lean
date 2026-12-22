import KroneckerReinekeFactorAvoidance

/-!
# Row systems for Kronecker representations

We construct the row system associated with a pair of Kronecker representations
and prove the rank inequality `strict_bound`. The separation argument uses
this bound on factors of the same slope to distinguish a stable orbit from
semistable representations of the same dimension vector outside that orbit.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Reineke.Factors
open Reineke.Incidence Module Set MeasureTheory KroneckerFiniteQuiverHom KroneckerReflectionPairModel
variable {m a b t n x y : ℕ}

def Weak (a b : ℕ) (M : PairRep m x y) : Prop :=
  ∀ U W, PairInvariant M U W → b * finrank ℂ U ≤ a * finrank ℂ W

def Strict (a b : ℕ) (M : PairRep m x y) : Prop :=
  ∀ U W, PairInvariant M U W → 0 < finrank ℂ U + finrank ℂ W →
    finrank ℂ U + finrank ℂ W < x + y → b * finrank ℂ U < a * finrank ℂ W

theorem factor_through {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : E →ₗ[ℂ] F) (q : E →ₗ[ℂ] H) (h : ∀ w, p w = 0 → q w = 0) :
    ∃ g : F →ₗ[ℂ] H, ∀ w, g (p w) = q w := by
  obtain ⟨j,hj⟩ := partialInverse p
  refine ⟨q.comp j, fun w => ?_⟩
  have he := h (j (p w) - w) (by rw [map_sub,hj,sub_self])
  exact sub_eq_zero.mp ((map_sub q _ _).symm.trans he)

def action (M : PairRep m x y) (v : Vectors a t x) : Row m a t →ₗ[ℂ] Space y where
  toFun w := ∑ i, ∑ j, w i j • M j (v i)
  map_add' w u := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z w := by simp [smul_smul, Finset.smul_sum]

theorem action_unit (M : PairRep m x y) (v : Vectors a t x) (i : Slots a t) (j : Fin m) :
    action M v (unitRow i j) = M j (v i) := by
  change (∑ k, ∑ l, unitRow i j k l • M l (v k)) = _
  rw [Finset.sum_eq_single i]
  · simp [unitRow, Pi.single_apply, ite_smul]
  · intro k _ hk
    simp [unitRow, Pi.single_eq_of_ne hk]
  · simp

def system (M : PairRep m x y) (N : PairRep m a b) (t : ℕ) :
    Vectors a t x →L[ℂ] rows N t →L[ℂ] Space y :=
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

def Unlinked (N : PairRep m a b) (M : PairRep m x y) : Prop :=
  ∀ (f : Space a →ₗ[ℂ] Space x) (g : Space b →ₗ[ℂ] Space y),
    (∀ j x, g (N j x) = M j (f x)) → f = 0

theorem no_common_kernel (M : PairRep m x y) (N : PairRep m a b) (hu : Unlinked N M)
    (v : Vectors a t x) (hv : ∀ w, system M N t v w = 0)
    (ht : ∀ i, v (.inr i) = 0) : v = 0 := by
  obtain ⟨g,hg⟩ := factor_through (Incidence.action N (frame a t)) (action M v)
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
      rw [Incidence.action_unit,action_unit] at him
      simpa [frame,e,Pi.basisFun_apply] using him
    exact LinearMap.congr_fun he
  funext i
  cases i with
  | inl i => rw [← hf,hz]; rfl
  | inr i => exact ht i

theorem invariant_pair (M : PairRep m x y) (N : PairRep m a b) (v : Vectors a t x) :
    PairInvariant M (tailSpan v) (LinearMap.range (system M N t v).toLinearMap) := by
  intro j x hx
  let W := LinearMap.range (system M N t v).toLinearMap
  suffices tailSpan v ≤ W.comap (M j) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hw : unitRow (.inr i) j ∈ rows N t := by
    change Incidence.action N (frame a t) (unitRow (.inr i) j) = 0
    rw [Incidence.action_unit]
    exact map_zero _
  exact ⟨⟨_,hw⟩,action_unit M v (.inr i) j⟩

theorem strict_bound (M : PairRep m x y) (N : PairRep m a b) (hs : Strict a b M)
    (hu : Unlinked N M) (v : Vectors a t x) (hv : v ≠ 0) (hr : rank (system M N t v) ≠ y) :
    b * finrank ℂ (tailSpan v) < a * rank (system M N t v) := by
  let W := LinearMap.range (system M N t v).toLinearMap
  have hW : finrank ℂ W ≤ y := by simpa [Space] using W.finrank_le
  have hU : finrank ℂ (tailSpan v) ≤ x := by simpa [Space] using (tailSpan v).finrank_le
  change finrank ℂ W ≠ y at hr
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
  exact hw


/-- A stable source of the full dimension admits no morphism nonzero at
the first vertex to a smaller semistable target of the same slope. -/
theorem unlinked_small (N : PairRep m a b) (M : PairRep m x y)
    (hs : PairStable N) (hm : Weak a b M) (hx : x < a) : Unlinked N M := by
  intro f g h
  by_contra hf
  have hk : PairInvariant N (LinearMap.ker f) (LinearMap.ker g) := by
    intro j z hz
    change g (N j z) = 0
    rw [h,show f z = 0 from hz,map_zero]
  have hi : PairInvariant M (LinearMap.range f) (LinearMap.range g) := by
    rintro j _ ⟨z,rfl⟩
    exact ⟨N j z,h j z⟩
  have hu := f.finrank_range_add_finrank_ker
  have hv := g.finrank_range_add_finrank_ker
  have hd := (LinearMap.range f).finrank_le
  rw [show finrank ℂ (Space a) = a by simp [Space]] at hu
  rw [show finrank ℂ (Space b) = b by simp [Space]] at hv
  rw [show finrank ℂ (Space x) = x by simp [Space]] at hd
  have hp : 0 < finrank ℂ (LinearMap.range f) :=
    Nat.pos_of_ne_zero fun h0 => hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  have hlt : b * finrank ℂ (LinearMap.ker f) < a * finrank ℂ (LinearMap.ker g) := by
    exact_mod_cast sub_neg.mp (hs _ _ hk (by omega) (by omega))
  have hw := Nat.add_lt_add_of_le_of_lt (hm _ _ hi) hlt
  rw [← Nat.mul_add,← Nat.mul_add,hu,hv,Nat.mul_comm] at hw
  exact lt_irrefl _ hw

end Reineke.Factors
