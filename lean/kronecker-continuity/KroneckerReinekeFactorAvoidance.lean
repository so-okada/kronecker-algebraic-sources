import KroneckerReinekeBlockRows

/-! The coefficient space is fixed by the full dimension (a,b). The vector
space on which we test the block operator has dimensions (x,y), potentially
a proper equal-slope subquotient. The result holds off a null set so that
the same rows can serve all factors. -/
noncomputable section
set_option autoImplicit false
namespace Reineke.Factors
open Reineke.Incidence Module Set MeasureTheory KroneckerSchofield KroneckerFiniteQuiverHom

abbrev Vectors (a t x : ℕ) := Slots a t → Space x
variable {a b t n s x y : ℕ}

def tailSpan (v : Vectors a t x) : Submodule ℂ (Space x) :=
  Submodule.span ℂ (range fun i => v (.inr i))

abbrev Param (a t x s : ℕ) :=
  (Fin a → Space x) × (Space s →L[ℂ] Space x) × (Fin t → Space s)

def assemble (p : Param a t x s) : Vectors a t x :=
  Sum.elim p.1 fun i => p.2.1 (p.2.2 i)

theorem smooth_assemble : Differentiable ℂ (assemble (x := x) (a := a) (t := t) (s := s)) := by
  apply differentiable_pi.mpr
  rintro (i|i)
  · change Differentiable ℂ (fun p : Param a t x s => p.1 i)
    fun_prop
  · change Differentiable ℂ (fun p : Param a t x s => p.2.1 (p.2.2 i))
    fun_prop

theorem assemble_surj (v : Vectors a t x) :
    ∃ p : Param a t x (finrank ℂ (tailSpan v)), assemble p = v := by
  let U := tailSpan v
  let e : Space (finrank ℂ U) ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq _ _ (by simp [Space])
  let z : Fin t → U := fun i => ⟨v (.inr i), Submodule.subset_span ⟨i,rfl⟩⟩
  refine ⟨(fun i => v (.inl i), (U.subtype.comp e.toLinearMap).toContinuousLinearMap,
    fun i => e.symm (z i)), ?_⟩
  funext i
  cases i with
  | inl => rfl
  | inr i =>
    change (e (e.symm (z i))).val = _
    exact congrArg Subtype.val (e.apply_symm_apply (z i))

theorem small_dimension (hx : x ≤ a) (hn : 2*a*a < n) (ht : a+t = n*b) (hs : s ≤ a)
    {r : ℕ} (hr : b*s < a*r) :
    finrank ℂ (Param a t x s) < n*a*r := by
  have hp : finrank ℂ (Param a t x s) = a*x + (s*x + t*s) := by
    simp [Param, finrank_prod, clm_rank, Space, finrank_pi_fintype]
  rw [hp]
  calc
    _ ≤ a*a + (a*a + (n*b)*s) :=
      Nat.add_le_add (Nat.mul_le_mul_left a hx) (Nat.add_le_add (Nat.mul_le_mul hs hx)
        (Nat.mul_le_mul_right _ (by omega)))
    _ = 2*a*a + n*(b*s) := by ring
    _ < n + n*(b*s) := Nat.add_lt_add_right hn _
    _ = n*(b*s+1) := by ring
    _ ≤ n*(a*r) := Nat.mul_le_mul_left n hr
    _ = _ := by ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

set_option maxHeartbeats 1000000 in
theorem avoiding_rows [MeasurableSpace (Fin (n*a) → E)] [BorelSpace (Fin (n*a) → E)]
    (μ : Measure (Fin (n*a) → E)) [μ.IsAddHaarMeasure]
    (T : Vectors a t x →L[ℂ] E →L[ℂ] Space y) (hx : x ≤ a) (he : b*x = a*y)
    (hn : 2*a*a < n) (ht : a+t = n*b)
    (h : ∀ v, v ≠ 0 → rank (T v) ≠ y → b * finrank ℂ (tailSpan v) < a * rank (T v)) :
    ∀ᵐ w ∂μ, ∀ v, (∀ i, T v (w i) = 0) → v = 0 := by
  classical
  let Z := {v : Vectors a t x | v ≠ 0 ∧ rank (T v) = finrank ℂ (Space y)}
  have hZ : μ (bad T Z) = 0 := by
    apply full_null
    simp only [Slots, Fintype.card_sum, Fintype.card_fin, ht, Space, finrank_fin_fun]
    rw [Nat.mul_assoc,he, Nat.mul_assoc]
  let S := fun s : ℕ => {p : Param a t x s |
    s ≤ a ∧ b*s < a*rank (T (assemble p))}
  have hz (s : ℕ) : μ (bad (T ∘ assemble) (S s)) = 0 := by
    refine bad_null μ _ (T.differentiable.comp smooth_assemble) _ ?_
    exact fun _ hp => small_dimension hx hn ht hp.1 hp.2
  have hall : μ (bad T Z ∪ ⋃ s, bad (T ∘ assemble) (S s)) = 0 :=
    measure_union_null hZ (measure_iUnion_null hz)
  have hout : ∀ᵐ w ∂μ, w ∉ bad T Z ∪ ⋃ s, bad (T ∘ assemble) (S s) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hall
  filter_upwards [hout] with w hw v hv
  by_contra hne
  apply hw
  by_cases hr : rank (T v) = y
  · exact Or.inl ⟨v,⟨hne,hr.trans (by simp [Space])⟩,hv⟩
  obtain ⟨p,hp⟩ := assemble_surj v
  refine Or.inr (mem_iUnion.mpr ⟨_,p,⟨?_,?_⟩,?_⟩)
  · exact le_trans (by simpa [Space] using (tailSpan v).finrank_le :
      finrank ℂ (tailSpan v) ≤ x) hx
  · rw [hp]
    exact h v hne hr
  · simp only [Function.comp_apply, hp]
    exact hv

end Reineke.Factors
