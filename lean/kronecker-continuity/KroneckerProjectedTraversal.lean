import KroneckerManuscriptTraversalLifting

/-!
# Projection of traversals to the base quiver

Manuscript references include Definition 7.59, Lemma 7.60, Definition 7.61, Lemma 7.62.
-/

noncomputable section
set_option autoImplicit false
namespace KroneckerManuscriptQuiverDefinitions.Quiver
variable {Q T : Quiver} {x y : Q.Vert}

/-- Definition 7.59(1). Projection applies the homomorphism to every arrow, retaining the signs. -/
def Traversal.project (q : Hom Q T) {x y : Q.Vert} (γ : Traversal Q x y) :
    Traversal T (q.vertex x) (q.vertex y) :=
  match γ with
  | .nil .(x) => .nil (q.vertex x)
  | .forward δ a h => (q.map_target a) ▸
      Traversal.forward (δ.project q) (q.edge a) ((q.map_source a).trans (congrArg q.vertex h))
  | .backward δ a h => (q.map_source a) ▸
      Traversal.backward (δ.project q) (q.edge a) ((q.map_target a).trans (congrArg q.vertex h))

/-- Reverse order permits induction by removing the final traversal step. -/
def Traversal.signed {x y : Q.Vert} (γ : Traversal Q x y) : List (Bool × Q.Arrow) :=
  match γ with
  | .nil .(x) => []
  | .forward δ a _ => (true,a) :: δ.signed
  | .backward δ a _ => (false,a) :: δ.signed

private theorem signed_cast {z : Q.Vert} (h : y = z) (γ : Traversal Q x y) :
    (h ▸ γ : Traversal Q x z).signed = γ.signed := by cases h; rfl

theorem Traversal.signed_project (q : Hom Q T) (γ : Traversal Q x y) :
    (γ.project q).signed = γ.signed.map (fun a => (a.1,q.edge a.2)) := by
  induction γ with
  | nil => rfl
  | forward _ _ _ ih => rw [project,signed_cast,signed,signed,List.map_cons,ih]
  | backward _ _ _ ih => rw [project,signed_cast,signed,signed,List.map_cons,ih]

/-- Definition 7.59. Arrow traversals and lifts. -/
abbrev TraversalsFrom (Q : Quiver) (x : Q.Vert) := Σ y, Traversal Q x y
/-- Definition 7.59. Arrow traversals and lifts. -/
abbrev Traversals (Q : Quiver) := Σ x, TraversalsFrom Q x

/-- Definition 7.59(1). The projection of a traversal, including its two endpoints. -/
def projection (q : Hom Q T) (γ : Traversals Q) : Traversals T :=
  ⟨q.vertex γ.1,q.vertex γ.2.1,γ.2.2.project q⟩

private theorem by_arrows {A : Type} (f : Q.Arrow → A)
    (hs : ∀ v : Q.Vert, Function.Injective (fun a : {a // Q.source a = v} => f a.val))
    (ht : ∀ v : Q.Vert, Function.Injective (fun a : {a // Q.target a = v} => f a.val))
    (γ : Traversal Q x y) {z : Q.Vert} (δ : Traversal Q x z)
    (h : γ.signed.map (fun a => (a.1,f a.2)) = δ.signed.map (fun a => (a.1,f a.2))) :
    (⟨y,γ⟩ : TraversalsFrom Q x) = ⟨z,δ⟩ := by
  induction γ generalizing z with
  | nil => cases δ <;> simp_all [Traversal.signed]
  | @forward v γ a ha ih =>
    cases δ with
    | nil => simp [Traversal.signed] at h
    | backward => simp [Traversal.signed] at h
    | @forward w δ b hb =>
      simp [Traversal.signed] at h
      obtain ⟨rfl,hδ⟩ := Sigma.mk.inj (ih δ h.2)
      have he : a = b := congrArg Subtype.val (hs v (a₁:=⟨a,ha⟩) (a₂:=⟨b,hb⟩) h.1)
      cases he
      cases eq_of_heq hδ
      rfl
  | @backward v γ a ha ih =>
    cases δ with
    | nil => simp [Traversal.signed] at h
    | forward => simp [Traversal.signed] at h
    | @backward w δ b hb =>
      simp [Traversal.signed] at h
      obtain ⟨rfl,hδ⟩ := Sigma.mk.inj (ih δ h.2)
      have he : a = b := congrArg Subtype.val (ht v (a₁:=⟨a,ha⟩) (a₂:=⟨b,hb⟩) h.1)
      cases he
      cases eq_of_heq hδ
      rfl

private theorem signed_ext (γ δ : Traversals Q) (h : γ.1 = δ.1)
    (hs : γ.2.2.signed = δ.2.2.signed) : γ = δ := by
  rcases γ with ⟨u,v,γ⟩
  rcases δ with ⟨w,z,δ⟩
  change u = w at h
  subst w
  exact congrArg (Sigma.mk u : TraversalsFrom Q u → Traversals Q)
    (by_arrows (Q:=Q) id (fun _ => Subtype.val_injective) (fun _ => Subtype.val_injective)
      γ δ (congrArg (List.map (fun a : Bool × Q.Arrow => (a.1,id a.2))) hs))

variable (p : Covering Q T) {u v : T.Vert}

/-- Lemma 7.62, Claim 1. The lifted traversal projects to the given traversal. -/
theorem projection_lifted (γ : Traversal T u v) (l : (liftSpace p γ).Data) :
    projection p.toHom ⟨_,_,liftedTraversal p γ l⟩ = ⟨u,v,γ⟩ := by
  apply signed_ext _ _ ((liftSpace p γ).start_over l)
  change ((liftedTraversal p γ l).project p.toHom).signed = γ.signed
  rw [Traversal.signed_project]
  induction γ with
  | nil => rfl
  | forward γ a ha ih =>
    rcases l with ⟨m,b⟩
    exact congrArg₂ List.cons (congrArg (Prod.mk true) b.property.2) (ih m)
  | backward γ a ha ih =>
    rcases l with ⟨m,b⟩
    exact congrArg₂ List.cons (congrArg (Prod.mk false) b.property.2) (ih m)

/-- Lemma 7.60. For a prescribed initial vertex, there is a unique traversal projecting to the
given one. See also Lemma 7.62. -/
theorem unique_projected_traversal (γ : Traversal T u v) (x : Q.Vert) (hx : p.vertex x = u) :
    ∃! δ : Traversals Q, δ.1 = x ∧ projection p.toHom δ = ⟨u,v,γ⟩ := by
  let l := Lift p γ x hx
  refine ⟨⟨_,_,liftedTraversal p γ l⟩,⟨lift_start p γ x hx,projection_lifted p γ l⟩,?_⟩
  suffices ∀ A B : Traversals Q, A.1 = B.1 → projection p.toHom A = projection p.toHom B →
      A = B from fun A h => this A _ (h.1.trans (lift_start p γ x hx).symm)
        (h.2.trans (projection_lifted p γ l).symm)
  rintro ⟨a,b,α⟩ ⟨c,d,β⟩ h he
  change a = c at h
  subst c
  have hsig := congrArg (fun t : Traversals T => t.2.2.signed) he
  change (α.project p.toHom).signed = (β.project p.toHom).signed at hsig
  rw [Traversal.signed_project,Traversal.signed_project] at hsig
  apply congrArg (Sigma.mk a : TraversalsFrom Q a → Traversals Q)
  exact by_arrows (Q:=Q) p.edge
    (fun v _ _ h => (p.source_bijective v).1 (Subtype.ext h))
    (fun v _ _ h => (p.target_bijective v).1 (Subtype.ext h)) α β hsig

end KroneckerManuscriptQuiverDefinitions.Quiver
