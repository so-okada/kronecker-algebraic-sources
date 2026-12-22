import KroneckerIncidencePresentation
import KroneckerDimensionedSupportClasses

/-!
# Transport of quivers with dimensions

Manuscript references include Definition 7.64.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open KroneckerManuscriptQuiverDefinitions
attribute [local instance] Classical.propDecidable Classical.decEq
namespace KroneckerDimensionedQuiverTransport
open KroneckerIncidencePresentation KroneckerColoredIncidenceIso KroneckerReflectedSupportClasses
open KroneckerDimensionedSupportClasses KroneckerRetainedBlockSupport

/-- Definition 7.64(3). A colored bipartite quiver with vertex dimensions. This ambient type allows
dimension zero. -/
structure Object where
  Q : ColoredQuiver (Fin 3)
  B : Q.1.Bipartition
  dim : Q.1.Vert → ℕ

/-- Definition 7.64(3). An isomorphism must preserve colors, the bipartition and all vertex
dimensions. -/
def related (X Y : Object) : Prop :=
  ∃ f : X.Q.Iso Y.Q, X.B.Iso Y.B f.quiverIso ∧
    ∀ v, Y.dim (f.quiverIso.vertexEquiv v) = X.dim v

/-- Definition 7.64(3). The isomorphism relation on dimensioned colored bipartite quivers. -/
def classes : Setoid Object where
  r := related
  iseqv := by
    constructor
    · intro X
      exact ⟨ColoredQuiver.Iso.refl _,⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩,fun _ => rfl⟩
    · rintro X Y ⟨e,h,d⟩
      refine ⟨e.symm,⟨?_,?_⟩,?_⟩
      · intro v
        have hv := (h.1 (e.quiverIso.vertexEquiv.symm v)).symm
        rw [Equiv.apply_symm_apply] at hv
        exact hv
      · intro v
        have hv := (h.2 (e.quiverIso.vertexEquiv.symm v)).symm
        rw [Equiv.apply_symm_apply] at hv
        exact hv
      · intro v
        have hv := (d (e.quiverIso.vertexEquiv.symm v)).symm
        rw [Equiv.apply_symm_apply] at hv
        exact hv
    · rintro X Y Z ⟨e,h,d⟩ ⟨f,k,c⟩
      exact ⟨e.trans f,⟨fun v => (k.1 _).trans (h.1 v),fun v => (k.2 _).trans (h.2 v)⟩,
        fun v => (c _).trans (d v)⟩

def present (X : ColoredBlock) : Object where
  Q := quiver X.coloring
  B := {
    sources := Set.range Sum.inl
    sinks := Set.range Sum.inr
    disjoint := Set.disjoint_left.mpr (by
      rintro v ⟨x,hx⟩ ⟨y,hy⟩
      cases hx.trans hy.symm)
    exhaustive := by ext v; cases v <;> simp
    source_mem a := ⟨a.val.1,rfl⟩
    target_mem a := ⟨a.val.2,rfl⟩ }
  dim := Sum.elim (fun s => Module.finrank ℂ (X.block.Space s)) (fun _ => 1)

private def part {A B V W : Type} (l : A → V) (r : B → W)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (f : V ≃ W) (h : ∀ v, f v ∈ Set.range r ↔ v ∈ Set.range l) : A ≃ B :=
  (Equiv.ofInjective l hl).trans ((Equiv.subtypeEquiv f (fun v => (h v).symm)).trans
    (Equiv.ofInjective r hr).symm)

private theorem part_apply {A B V W : Type} (l : A → V) (r : B → W)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (f : V ≃ W) (h : ∀ v, f v ∈ Set.range r ↔ v ∈ Set.range l) (a : A) :
    r (part l r hl hr f h a) = f (l a) := by
  exact congrArg Subtype.val ((Equiv.ofInjective r hr).apply_symm_apply
    ((Equiv.subtypeEquiv f (fun v => (h v).symm)) ((Equiv.ofInjective l hl) a)))

/-- Both directions are needed to count the actual support classes. -/
theorem present_iff (X Y : ColoredBlock) :
    related (present X) (present Y) ↔ dimensionedSetoid.r X Y := by
  constructor
  · rintro ⟨f,h,d⟩
    let F := f.quiverIso.vertexEquiv
    let s : X.block.Source ≃ Y.block.Source :=
      part Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective F h.1
    let t : X.block.Sink ≃ Y.block.Sink :=
      part Sum.inr Sum.inr Sum.inr_injective Sum.inr_injective F h.2
    have hs (x : X.block.Source) : Sum.inl (s x) = F (.inl x) :=
      part_apply Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective F h.1 x
    have ht (i : X.block.Sink) : Sum.inr (t i) = F (.inr i) :=
      part_apply Sum.inr Sum.inr Sum.inr_injective Sum.inr_injective F h.2 i
    have edge (x : X.block.Source) (i : X.block.Sink) (hx : linearSupport X.block x i) :
        ∃ hy : linearSupport Y.block (s x) (t i),
          Y.coloring.color (s x) (t i) hy = X.coloring.color x i hx := by
      let a : (present X).Q.1.Edge := ⟨(x,i),hx⟩
      have ha : (f.quiverIso.arrowEquiv a).val.1 = s x :=
        Sum.inl.inj ((f.quiverIso.map_source a).trans (hs x).symm)
      have hb : (f.quiverIso.arrowEquiv a).val.2 = t i :=
        Sum.inr.inj ((f.quiverIso.map_target a).trans (ht i).symm)
      have hc := f.preserves_color a
      generalize f.quiverIso.arrowEquiv a = b at ha hb hc
      rcases b with ⟨⟨y,j⟩,hy⟩
      change y = s x at ha
      change j = t i at hb
      subst y j
      exact ⟨hy,hc⟩
    refine ⟨⟨s,t,?_,fun x i hx => (edge x i hx).choose_spec⟩,?_⟩
    · intro x i
      refine ⟨fun hy => ?_,fun hx => (edge x i hx).choose⟩
      obtain ⟨a,ha⟩ := f.quiverIso.arrowEquiv.surjective ⟨(s x,t i),hy⟩
      have ha₁ := f.quiverIso.map_source a
      have ha₂ := f.quiverIso.map_target a
      rw [ha] at ha₁ ha₂
      have hx : x = a.val.1 := Sum.inl.inj (F.injective ((hs x).symm.trans ha₁))
      have hi : i = a.val.2 := Sum.inr.inj (F.injective ((ht i).symm.trans ha₂))
      rw [hx,hi]
      exact a.property
    · intro x
      exact (congrArg (present Y).dim (hs x)).trans (d (.inl x))
  · rintro ⟨e,he⟩
    let f : (present X).Q.Iso (present Y).Q := {
      quiverIso := {
        vertexEquiv := Equiv.sumCongr e.source e.sink
        arrowEquiv := Equiv.subtypeEquiv (Equiv.prodCongr e.source e.sink)
          (fun a => (e.incidence a.1 a.2).symm)
        map_source := fun _ => rfl
        map_target := fun _ => rfl }
      preserves_color := fun a => e.color _ _ a.property }
    refine ⟨f,?_,?_⟩
    · constructor <;> intro v <;> cases v <;> simp [f,present,Set.mem_range]
    · rintro (s|t)
      · exact he s
      · rfl

def classEmbedding : Quotient dimensionedSetoid ↪ Quotient classes where
  toFun := Quotient.lift (fun X => Quotient.mk classes (present X))
    (fun X Y h => Quotient.sound ((present_iff X Y).mpr h))
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ X =>
      induction b using Quotient.inductionOn with
      | _ Y =>
        intro h
        exact Quotient.sound ((present_iff X Y).mp (Quotient.exact h))

end KroneckerDimensionedQuiverTransport
