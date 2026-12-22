import KroneckerPublishedModuli
import Mathlib.GroupTheory.Perm.Basic

/-! Integer potentials detect when a finite support admits word labels.
On the word cover itself every arrow weighting admits a potential. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli

def Exact (D : Datum) (w : D.A → ℤ) : Prop :=
  ∃ n : D.V → ℤ, ∀ e, n (D.target e) = n (D.source e) + w e

/-- It suffices to integrate each single-arrow indicator. When imposing
the constraint for a new arrow, translate the entire target level on
the left. Every earlier arrow has both endpoints on the same level. -/
theorem integrable_of_indicators (D : Datum) [DecidableEq D.A]
    (h : ∀ a : D.A, Exact D (fun e => if e = a then 1 else 0))
    {C : Type} (c : D.A → C) :
    ∃ n : D.V → FreeGroup C, ∀ e, n (D.target e) = n (D.source e) * FreeGroup.of (c e) := by
  have aux (s : Finset D.A) :
      ∃ n : D.V → FreeGroup C, ∀ e ∈ s,
        n (D.target e) = n (D.source e) * FreeGroup.of (c e) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, fun _ he => (Finset.notMem_empty _ he).elim⟩
    | @insert a s ha ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨p,hp⟩ := h a
      have hne : p (D.source a) ≠ p (D.target a) := by
        have hstep := hp a
        simp at hstep
        omega
      let k := n (D.source a) * FreeGroup.of (c a) * (n (D.target a))⁻¹
      refine ⟨fun v => (if p v = p (D.target a) then k else 1) * n v, ?_⟩
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · simp [hne,k]
      · have hne' : e ≠ a := fun hh => ha (hh ▸ he)
        have heq := hp e
        simp only [hne', ↓reduceIte,add_zero] at heq
        simp only [heq,hn e he,mul_assoc]
  obtain ⟨n,hn⟩ := aux Finset.univ
  exact ⟨n,fun e => hn e (Finset.mem_univ _)⟩

theorem integrable (D : Datum) (h : ∀ w, Exact D w) {C : Type} (c : D.A → C) :
    ∃ n : D.V → FreeGroup C, ∀ e, n (D.target e) = n (D.source e) * FreeGroup.of (c e) := by
  classical
  exact integrable_of_indicators D (fun _ => h _) c

section
variable {A : Type} (w : A → FreeGroup A → ℤ)

/-- The inverse permutation appends the letter and increments the height.
The direction is chosen because permutation multiplication composes on the left. -/
private def step (a : A) : Equiv.Perm (FreeGroup A × ℤ) where
  toFun p := (p.1 * (FreeGroup.of a)⁻¹, p.2 - w a (p.1 * (FreeGroup.of a)⁻¹))
  invFun p := (p.1 * FreeGroup.of a, p.2 + w a p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem location (g : FreeGroup A) (p : FreeGroup A × ℤ) :
    (FreeGroup.lift (step w) g p).1 = p.1 * g⁻¹ := by
  induction g using FreeGroup.induction_on generalizing p with
  | one => simp
  | of a => rw [FreeGroup.lift_apply_of]; rfl
  | inv_of a _ => rw [map_inv,FreeGroup.lift_apply_of,inv_inv]; rfl
  | mul x y hx hy => rw [map_mul,Equiv.Perm.mul_apply,hx,hy,mul_inv_rev,mul_assoc]

private def height (g : FreeGroup A) : ℤ :=
  (FreeGroup.lift (step w) g⁻¹ (1,0)).2

private theorem height_append (g : FreeGroup A) (a : A) :
    height w (g * FreeGroup.of a) = height w g + w a g := by
  unfold height
  rw [mul_inv_rev,map_mul,map_inv,FreeGroup.lift_apply_of,Equiv.Perm.mul_apply]
  change (FreeGroup.lift (step w) g⁻¹ (1,0)).2 + w a (FreeGroup.lift (step w) g⁻¹ (1,0)).1 = _
  rw [location,inv_inv,one_mul]

end

/-- Extend an arbitrary weighting by zero outside the occupied arrows.
The height of a word depends only on its free-group element. -/
theorem word_exact (D : Datum) (d : (wordCover D).V →₀ ℕ)
    (w : (coverDatum D d).A → ℤ) : Exact (coverDatum D d) w := by
  classical
  let W (a : D.A) (g : FreeGroup D.A) : ℤ :=
    if h : (wordCover D).source (a,g) ∈ d.support ∧
        (wordCover D).target (a,g) ∈ d.support then w ⟨(a,g),h⟩ else 0
  refine ⟨fun v => height W v.val.2, ?_⟩
  intro e
  change height W (e.val.2 * FreeGroup.of e.val.1) = height W e.val.2 + w e
  rw [height_append]
  have he : W e.val.1 e.val.2 = w e := by
    unfold W
    rw [dite_eq_left e.property]
    rfl
  rw [he]

end WeistLocalization
