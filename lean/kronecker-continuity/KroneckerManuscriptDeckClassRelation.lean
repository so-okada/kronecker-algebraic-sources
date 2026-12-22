import KroneckerManuscriptCoverClasses

/-! Deck classes are equivalence classes of the stated dimension-vector action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerManuscriptDeckClassRelation
open KroneckerManuscriptQuiverDefinitions
variable {Q T : Quiver} (p : Q.Hom T)

def identity : Quiver.Deck p where
  iso := Quiver.Iso.refl Q
  vertex_over _ := rfl
  arrow_over _ := rfl

def inverse (δ : Quiver.Deck p) : Quiver.Deck p where
  iso := δ.iso.symm
  vertex_over v := by
    have h := δ.vertex_over (δ.iso.vertexEquiv.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  arrow_over a := by
    have h := δ.arrow_over (δ.iso.arrowEquiv.symm a)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

def compose (δ ε : Quiver.Deck p) : Quiver.Deck p where
  iso := Quiver.Iso.trans δ.iso ε.iso
  vertex_over v := (ε.vertex_over _).trans (δ.vertex_over v)
  arrow_over a := (ε.arrow_over _).trans (δ.arrow_over a)

def Related (d e : Q.Vert → ℕ) : Prop :=
  ∃ δ : Quiver.Deck p, ∀ v, e (δ.iso.vertexEquiv v)=d v

theorem related_refl (d : Q.Vert → ℕ) : Related p d d := ⟨identity p,fun _ => rfl⟩

theorem related_symm {d e : Q.Vert → ℕ} (h : Related p d e) : Related p e d := by
  obtain ⟨δ,hδ⟩ := h
  refine ⟨inverse p δ,?_⟩
  intro v
  exact (hδ (δ.iso.vertexEquiv.symm v)).symm.trans
    (congrArg e (δ.iso.vertexEquiv.apply_symm_apply v))

theorem related_trans {d e f : Q.Vert → ℕ} (h : Related p d e) (k : Related p e f) :
    Related p d f := by
  obtain ⟨δ,hδ⟩ := h
  obtain ⟨ε,hε⟩ := k
  exact ⟨compose p δ ε,fun v => (hε (δ.iso.vertexEquiv v)).trans (hδ v)⟩

theorem mem_class_iff (d e : Q.Vert → ℕ) : e ∈ Quiver.DeckClass p d ↔ Related p d e := by
  constructor
  · rintro ⟨δ,rfl⟩
    exact ⟨δ,fun v => congrArg d (δ.iso.vertexEquiv.symm_apply_apply v)⟩
  · rintro ⟨δ,hδ⟩
    refine ⟨δ,?_⟩
    funext v
    exact (congrArg _ (δ.iso.vertexEquiv.apply_symm_apply v)).symm.trans
      (hδ (δ.iso.vertexEquiv.symm v))

theorem class_eq_iff (d e : Q.Vert → ℕ) :
    Quiver.DeckClass p d=Quiver.DeckClass p e ↔ Related p d e := by
  constructor
  · intro h
    have he := (mem_class_iff p e e).mpr (related_refl p e)
    rw [←h] at he
    exact (mem_class_iff p d e).mp he
  · intro h
    ext f
    rw [mem_class_iff,mem_class_iff]
    exact ⟨fun k => related_trans p (related_symm p h) k,fun k => related_trans p h k⟩

end KroneckerManuscriptDeckClassRelation
