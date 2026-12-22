import Mathlib.Topology.Homotopy.Basic

/-! Composing local deformations after shrinking their common domain around the diagonal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X]

def onSecond (U : Set (X × X)) : C(U,X) :=
  ⟨fun p => p.val.2,continuous_subtypeVal.snd⟩

def onFirst (U : Set (X × X)) : C(U,X) :=
  ⟨fun p => p.val.1,continuous_subtypeVal.fst⟩

def Moves (A : Set X) : Prop :=
  ∃ U : Set (X × X), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧ ∃ f : C(U,X),
    (onSecond U).Homotopic f ∧ ∀ p : U, p.val.1 = p.val.2 ∨ p.val.1 ∈ A → f p = p.val.1

theorem moves_empty (X : Type) [TopologicalSpace X] : Moves (∅ : Set X) := by
  exact ⟨Set.univ,isOpen_univ,fun _ => Set.mem_univ _,onSecond _,
    ContinuousMap.Homotopic.refl _,fun _ h => (h.resolve_right (fun h => h)).symm⟩

theorem moves_union {A B : Set X} (ha : Moves A) (hb : Moves B) : Moves (A ∪ B) := by
  obtain ⟨U,hu,hdu,f,hf,hfa⟩ := ha
  obtain ⟨V,hv,hdv,g,hg,hgb⟩ := hb
  let k : U → X × X := fun p => (p.val.1,f p)
  have hk : Continuous k := continuous_subtypeVal.fst.prodMk f.continuous
  let W := Subtype.val '' (k ⁻¹' V)
  have hw : IsOpen W := hu.isOpenMap_subtypeVal _ (hv.preimage hk)
  have hd (x : X) : (x,x) ∈ W := by
    let u : U := ⟨(x,x),hdu x⟩
    refine ⟨u,?_,rfl⟩
    change (u.val.1,f u) ∈ V
    rw [hfa u (Or.inl rfl)]
    exact hdv x
  have hsub : W ⊆ U := by rintro _ ⟨p,_,rfl⟩; exact p.property
  let i : C(W,U) := ⟨fun p => ⟨p.val,hsub p.property⟩,continuous_subtypeVal.subtype_mk _⟩
  have hv' (p : W) : k (i p) ∈ V := by
    obtain ⟨u,hu',heu⟩ := p.property
    rw [show i p = u from Subtype.ext heu.symm]
    exact hu'
  let j : C(W,V) := ⟨fun p => ⟨k (i p),hv' p⟩,(hk.comp i.continuous).subtype_mk _⟩
  refine ⟨W,hw,hd,g.comp j,?_,?_⟩
  · have h1 : (onSecond W).Homotopic (f.comp i) := hf.comp (ContinuousMap.Homotopic.refl i)
    have h2 : (f.comp i).Homotopic (g.comp j) := hg.comp (ContinuousMap.Homotopic.refl j)
    exact h1.trans h2
  · intro p hp
    apply hgb (j p)
    change p.val.1 = f (i p) ∨ p.val.1 ∈ B
    rcases hp with h | h | h
    · exact Or.inl (hfa (i p) (Or.inl h)).symm
    · exact Or.inl (hfa (i p) (Or.inr h)).symm
    · exact Or.inr h

theorem moves_finite {ι : Type} (A : ι → Set X) (h : ∀ i, Moves (A i)) (s : Finset ι) :
    Moves (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using moves_empty X
  | insert i s _ ih =>
    rw [show (⋃ j ∈ insert i s, A j) = A i ∪ ⋃ j ∈ s, A j by ext; simp]
    exact moves_union (h i) ih

theorem moves_compact [CompactSpace X]
    (h : ∀ x : X, ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ Moves A) :
    ∃ U : Set (X × X), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧
      (onSecond U).Homotopic (onFirst U) := by
  choose A ho hx hm using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover A ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨U,hu,hd,f,hf,hfa⟩ := moves_finite A hm s
  have he : f = onFirst U := ContinuousMap.ext fun p => hfa p (Or.inr (hs (Set.mem_univ _)))
  exact ⟨U,hu,hd,he ▸ hf⟩

end KingWalterExperiment
