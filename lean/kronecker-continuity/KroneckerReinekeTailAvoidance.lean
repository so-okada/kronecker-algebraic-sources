import KroneckerReinekeProjectiveAvoidance

/-! The first a slots are reserved for a prescribed relation. Stratify
the other t slots by the dimension of the subspace they span.

This step enters the separation of stable Kronecker orbits in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Incidence
open Module Set MeasureTheory KroneckerSchofield KroneckerFiniteQuiverHom

abbrev Slots (a t : ℕ) := Fin a ⊕ Fin t
abbrev Input (a t : ℕ) := Slots a t → Space a

variable {a b t n s : ℕ}

def tailSpan (v : Input a t) : Submodule ℂ (Space a) :=
  Submodule.span ℂ (range fun i => v (.inr i))

abbrev Param (a t s : ℕ) :=
  (Fin a → Space a) × (Space s →L[ℂ] Space a) × (Fin t → Space s)

def assemble (p : Param a t s) : Input a t :=
  Sum.elim p.1 fun i => p.2.1 (p.2.2 i)

theorem smooth_assemble : Differentiable ℂ (assemble (a := a) (t := t) (s := s)) := by
  apply differentiable_pi.mpr
  rintro (i|i)
  · change Differentiable ℂ (fun p : Param a t s => p.1 i)
    fun_prop
  · change Differentiable ℂ (fun p : Param a t s => p.2.1 (p.2.2 i))
    fun_prop

theorem assemble_surj (v : Input a t) :
    ∃ p : Param a t (finrank ℂ (tailSpan v)), assemble p = v := by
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

theorem small_dimension (hn : 2*a*a < n) (ht : a+t = n*b) (hs : s ≤ a)
    {r : ℕ} (hr : b*s < a*r) :
    finrank ℂ (Param a t s) < n*a*r := by
  have hp : finrank ℂ (Param a t s) = a*a + (s*a + t*s) := by
    simp [Param, finrank_prod, clm_rank, Space, finrank_pi_fintype]
  rw [hp]
  calc
    _ ≤ a*a + (a*a + (n*b)*s) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ hs)
        (Nat.mul_le_mul_right _ (by omega))) _
    _ = 2*a*a + n*(b*s) := by ring
    _ < n + n*(b*s) := Nat.add_lt_add_right hn _
    _ = n*(b*s+1) := by ring
    _ ≤ n*(a*r) := Nat.mul_le_mul_left n hr
    _ = _ := by ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

set_option maxHeartbeats 1000000 in
theorem avoiding_rows (T : Input a t →L[ℂ] E →L[ℂ] Space b)
    (hn : 2*a*a < n) (ht : a+t = n*b)
    (h : ∀ v, v ≠ 0 → rank (T v) ≠ b → b * finrank ℂ (tailSpan v) < a * rank (T v)) :
    ∃ w : Fin (n*a) → E, ∀ v, (∀ i, T v (w i) = 0) → v = 0 := by
  classical
  borelize (Fin (n*a) → E)
  let μ : Measure (Fin (n*a) → E) := Measure.addHaar
  let Z := {v : Input a t | v ≠ 0 ∧ rank (T v) = finrank ℂ (Space b)}
  have hZ : μ (bad T Z) = 0 := by
    apply full_null
    simp only [Slots, Fintype.card_sum, Fintype.card_fin, ht, Space, finrank_fin_fun]
    ring
  let S := fun s : ℕ => {p : Param a t s |
    s ≤ a ∧ b*s < a*rank (T (assemble p))}
  have hz (s : ℕ) : μ (bad (T ∘ assemble) (S s)) = 0 := by
    refine bad_null μ _ (T.differentiable.comp smooth_assemble) _ ?_
    exact fun _ hp => small_dimension hn ht hp.1 hp.2
  have hall : μ (bad T Z ∪ ⋃ s, bad (T ∘ assemble) (S s)) = 0 :=
    measure_union_null hZ (measure_iUnion_null hz)
  by_contra! hf
  have he : bad T Z ∪ (⋃ s, bad (T ∘ assemble) (S s)) = (univ : Set (Fin (n*a) → E)) := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨v,hw,hv⟩ := hf w
    by_cases hr : rank (T v) = b
    · exact Or.inl ⟨v,⟨hv,hr.trans (by simp [Space])⟩,hw⟩
    obtain ⟨p,hp⟩ := assemble_surj v
    refine Or.inr (mem_iUnion.mpr ⟨_,p,⟨?_,?_⟩,?_⟩)
    · simpa [Space] using (tailSpan v).finrank_le
    · rw [hp]
      exact h v hv hr
    · simp only [Function.comp_apply, hp]
      exact hw
  rw [he] at hall
  exact (IsOpen.measure_pos μ isOpen_univ Set.univ_nonempty).ne' hall

end Reineke.Incidence
