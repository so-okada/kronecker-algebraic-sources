import KroneckerPublishedModuli
import Mathlib.Algebra.Group.End

/-! A connected quiver with at most one incoming and one outgoing arrow
of each colour embeds as a full subquiver of the word cover whenever
free-group vertex labels realize the arrow colours. -/
noncomputable section
set_option autoImplicit false
namespace WeistLocalization
open KroneckerPublishedModuli

/-- Extend a matching between two finite lists of distinct points. -/
private theorem extend_matching {V X : Type} [Fintype V] (f g : V → X)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ p : Equiv.Perm X, ∀ v, p (f v) = g v := by
  classical
  suffices ∀ S : Finset V, ∃ p : Equiv.Perm X, ∀ v ∈ S, p (f v) = g v by
    obtain ⟨p,hp⟩ := this Finset.univ
    exact ⟨p,fun v => hp v (Finset.mem_univ v)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun _ hv => (Finset.notMem_empty _ hv).elim⟩
  | @insert a S ha ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨(Equiv.swap (p (f a)) (g a) : Equiv.Perm X) * p, ?_⟩
    intro v hv
    rw [Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Equiv.swap_apply_left _ _
    · have hne : v ≠ a := fun e => ha (e ▸ hv)
      have h₁ : p (f v) ≠ p (f a) := fun e => hne (hf (p.injective e))
      have h₂ : p (f v) ≠ g a := fun e => hne (hg ((hp v hv).symm.trans e))
      exact (Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans (hp v hv)

variable (D : Datum)

/-- A missing incoming arrow sends a vertex into a disjoint copy.
Thus the permutation detects absence as well as presence of an arrow. -/
private theorem colour_perms {C : Type} (c : D.A → C)
    (hs : Function.Injective (fun e => (D.source e, c e)))
    (ht : Function.Injective (fun e => (D.target e, c e))) (i : C) :
    ∃ p : Equiv.Perm (D.V × Bool), ∀ u v : D.V,
      p (v,false) = (u,false) ↔ ∃ e, D.source e = u ∧ D.target e = v ∧ c e = i := by
  classical
  let g (v : D.V) : D.V × Bool :=
    if h : ∃ e, D.target e = v ∧ c e = i then (D.source h.choose,false) else (v,true)
  have gi : Function.Injective g := by
    intro u v he
    unfold g at he
    split_ifs at he with hu hv
    · have e : hu.choose = hv.choose :=
        hs (Prod.ext (congrArg (fun z : D.V × Bool => z.1) he) (hu.choose_spec.2.trans hv.choose_spec.2.symm))
      exact hu.choose_spec.1.symm.trans ((congrArg D.target e).trans hv.choose_spec.1)
    · cases he
    · cases he
    · exact congrArg Prod.fst he
  obtain ⟨p,hp⟩ := extend_matching (fun v => (v,false)) g (fun _ _ h => congrArg Prod.fst h) gi
  refine ⟨p, ?_⟩
  intro u v
  rw [hp]
  constructor
  · intro he
    unfold g at he
    split at he
    · rename_i h
      exact ⟨h.choose,congrArg Prod.fst he,h.choose_spec⟩
    · cases he
  · rintro ⟨e,hs',ht',hc'⟩
    have h : ∃ a, D.target a = v ∧ c a = i := ⟨e,ht',hc'⟩
    have he : h.choose = e := ht (Prod.ext (h.choose_spec.1.trans ht'.symm)
      (h.choose_spec.2.trans hc'.symm))
    unfold g
    rw [dite_eq_left h,he,hs']

variable (hc : Connected D) {C : Type} (c : D.A → C)
  (hs : Function.Injective (fun e => (D.source e, c e)))
  (ht : Function.Injective (fun e => (D.target e, c e)))
  (n : D.V → FreeGroup C)
  (h : ∀ e, n (D.target e) = n (D.source e) * FreeGroup.of (c e))

include hc hs ht h in
private theorem label_action :
    ∃ σ : C → Equiv.Perm (D.V × Bool),
      (∀ i u v, σ i (v,false) = (u,false) ↔
        ∃ e, D.source e = u ∧ D.target e = v ∧ c e = i) ∧
      ∀ u v, FreeGroup.lift σ (n u) (u,false) = FreeGroup.lift σ (n v) (v,false) := by
  choose σ hσ using colour_perms D c hs ht
  have edge (e : D.A) :
      FreeGroup.lift σ (n (D.target e)) (D.target e,false) =
      FreeGroup.lift σ (n (D.source e)) (D.source e,false) := by
    rw [h e, map_mul, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of,
      (hσ (c e) (D.source e) (D.target e)).mpr ⟨e,rfl,rfl,rfl⟩]
  refine ⟨σ,hσ,?_⟩
  intro u v
  induction hc u v with
  | refl => rfl
  | tail _ step ih =>
    apply ih.trans
    rcases step with ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (edge e).symm
    · exact edge e

include hc hs ht h in
theorem labels_injective : Function.Injective n := by
  obtain ⟨σ,_,ha⟩ := label_action D hc c hs ht n h
  intro u v huv
  have e := ha u v
  rw [huv] at e
  exact congrArg Prod.fst ((FreeGroup.lift σ (n v)).injective e)

include hc hs ht h in
theorem labels_full (u v : D.V) (i : C) (he : n v = n u * FreeGroup.of i) :
    ∃ e, D.source e = u ∧ D.target e = v ∧ c e = i := by
  obtain ⟨σ,hσ,ha⟩ := label_action D hc c hs ht n h
  have e := ha v u
  rw [he, map_mul, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of] at e
  exact (hσ i u v).mp ((FreeGroup.lift σ (n u)).injective e)

end WeistLocalization
