import KroneckerZeroSumTransport
import KroneckerGradedMarkedBranchCounts
import KroneckerStructuredBipartitions

/-! Classification of ordered markings of the actual complex zero-sum representations.
The finite carriers only choose representatives of the two vertex sets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
namespace KroneckerMarkedRepresentationClasses
open KroneckerManuscriptQuiverDefinitions KroneckerColoredIncidenceIso
open KroneckerRetainedBlockSupport KroneckerRetainedReflectionKernels
open KroneckerReflectionReindexing KroneckerSlotIsoTransport
open KroneckerManuscriptMarkedClasses KroneckerManuscriptMarkedCounts KroneckerFiniteColoredTables
open KroneckerSaturatedTableAction KroneckerMarkedCarrierTransport
open KroneckerRetainedIsoTransport KroneckerColoredTableTransport
open Graph.ColoredSourceTrivalentTree
attribute [local instance] Classical.propDecidable Classical.decEq
abbrev Tree := Graph.ColoredSourceTrivalentTree
abbrev SupportIso (T U : Tree) :=
  ColoredIso (retainedColoring T.incidenceColors) (retainedColoring U.incidenceColors)

variable {T U : Tree} {k j : ℕ} {d : Fin k → Fin 3}

private theorem adjacent (e : SupportIso T U) (s : T.InternalSink) (i : T.Source) :
    U.incidence (e.sink i) (e.source s).val ↔ T.incidence i s.val :=
  (retained_support_iff U.incidence (e.source s) (e.sink i)).symm.trans
    ((e.incidence s i).trans (retained_support_iff T.incidence s i))

def relabelQuiver (e : SupportIso T U) : T.Q.Iso U.Q where
  quiverIso := {
    vertexEquiv := Equiv.sumCongr e.source e.sink
    arrowEquiv := Equiv.subtypeEquiv (Equiv.prodCongr e.source e.sink)
      (fun a => (adjacent e a.1 a.2).symm)
    map_source := fun _ => rfl
    map_target := fun _ => rfl }
  preserves_color a := e.color a.val.1 a.val.2
    ((retained_support_iff T.incidence _ _).mpr a.property)

private def neighbors (e : SupportIso T U) (s : T.InternalSink) :
    {i // T.incidence i s.val} ≃ {i // U.incidence i (e.source s).val} :=
  Equiv.subtypeEquiv e.sink (fun i => (adjacent e s i).symm)

/-- Coordinate permutation on the zero-sum kernel, identity on the sink line. -/
def relabelZS (e : SupportIso T U) : ColoredRepresentationIso T.ZS U.ZS where
  coloredIso := relabelQuiver e
  representationIso := {
    vertexIso := fun v => match v with
      | .inl s => kernelEquiv (neighbors e s)
      | .inr _ => LinearEquiv.refl ℂ ℂ
    commutes := by
      rintro ⟨⟨s,i⟩,h⟩
      apply LinearMap.ext
      intro x
      exact (kernel_equiv_projection (neighbors e s) ⟨i,h⟩ x).symm }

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

private theorem recover (f : T.Q.Iso U.Q)
    (h : T.bipartition.Iso U.bipartition f.quiverIso) :
    ∃ e : SupportIso T U, ∀ i : T.Source,
      f.quiverIso.vertexEquiv (.inr i) = Sum.inr (e.sink i) := by
  let F := f.quiverIso.vertexEquiv
  let s : T.InternalSink ≃ U.InternalSink :=
    part Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective F h.1
  let t : T.Source ≃ U.Source :=
    part Sum.inr Sum.inr Sum.inr_injective Sum.inr_injective F h.2
  have hs (x : T.InternalSink) : Sum.inl (s x) = F (.inl x) :=
    part_apply Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective F h.1 x
  have ht (i : T.Source) : Sum.inr (t i) = F (.inr i) :=
    part_apply Sum.inr Sum.inr Sum.inr_injective Sum.inr_injective F h.2 i
  have at_edge (x : T.InternalSink) (i : T.Source) (hx : T.incidence i x.val) :
      ∃ hu : U.incidence (t i) (s x).val,
        U.color ⟨(t i,(s x).val),hu⟩ = T.color ⟨(i,x.val),hx⟩ := by
    let a : T.Q.1.Edge := ⟨(x,i),hx⟩
    have ha : (f.quiverIso.arrowEquiv a).val.1 = s x :=
      Sum.inl.inj ((f.quiverIso.map_source a).trans (hs x).symm)
    have hb : (f.quiverIso.arrowEquiv a).val.2 = t i :=
      Sum.inr.inj ((f.quiverIso.map_target a).trans (ht i).symm)
    have hc := f.preserves_color a
    generalize f.quiverIso.arrowEquiv a = b at ha hb hc
    rcases b with ⟨⟨y,j⟩,hy⟩
    change y = s x at ha
    change j = t i at hb
    subst y
    subst j
    exact ⟨hy,hc⟩
  refine ⟨⟨s,t,?_,?_⟩, fun i => (ht i).symm⟩
  · intro x i
    rw [retained_support_iff,retained_support_iff]
    refine ⟨fun hu => ?_, fun hx => (at_edge x i hx).choose⟩
    obtain ⟨a,ha⟩ := f.quiverIso.arrowEquiv.surjective ⟨(s x,t i),hu⟩
    have ha₁ := f.quiverIso.map_source a
    have ha₂ := f.quiverIso.map_target a
    rw [ha] at ha₁ ha₂
    have hx : x = a.val.1 := Sum.inl.inj (F.injective ((hs x).symm.trans ha₁))
    have hi : i = a.val.2 := Sum.inr.inj (F.injective ((ht i).symm.trans ha₂))
    rw [hx, hi]
    exact a.property
  · intro x i hx
    exact (at_edge x i ((retained_support_iff T.incidence x i).mp hx)).choose_spec

/-- Definition 7.42. The zero-sum representation with its prescribed ordered slots. -/
def marked (T : Tree) (m : Fin k → T.Slots) : MarkedObject (Fin 3) k where
  quiver := T.Q
  bipartition := T.bipartition
  representation := T.ZS
  marking i := (.inr (m i).val.1,(m i).val.2)
  vacant i := (T.zs_vacant _ _).mpr (m i).property

/-- Exact marked linear isomorphism criterion, including the order of all slots. -/
theorem marked_iff (m : Fin k → T.Slots) (n : Fin k → U.Slots) :
    marked U n ∈ MarkedCIsom (marked T m) ↔
      ∃ e : SupportIso T U, ∀ i, slotEquiv e (m i) = n i := by
  constructor
  · rintro ⟨f,h,hf⟩
    obtain ⟨e,he⟩ := recover (T := T) (U := U) f.coloredIso h
    refine ⟨e,fun i => ?_⟩
    have hv := congrArg Prod.fst (hf i)
    change f.coloredIso.quiverIso.vertexEquiv (.inr (m i).val.1) = Sum.inr (n i).val.1 at hv
    have hc := congrArg Prod.snd (hf i)
    have hs := (he (m i).val.1).symm.trans hv
    exact Subtype.ext (Prod.ext (Sum.inr.inj hs) hc)
  · rintro ⟨e,he⟩
    refine ⟨relabelZS e,?_,fun i => ?_⟩
    · change T.bipartition.Iso U.bipartition (relabelQuiver e).quiverIso
      constructor <;> intro v <;> cases v <;>
        simp [bipartition,relabelQuiver,Set.mem_range]
    · exact congrArg (fun z : U.Slots => ((Sum.inr z.val.1 : U.Q.1.Vert), z.val.2)) (he i)

/-- Definition 7.42. Representatives of the marked zero-sum classes of dimension pair (j,j+1) with
colors d. -/
structure Data (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) where
  tree : Tree
  source : tree.ZS.SrcDim tree.bipartition = j
  sink : tree.ZS.SnkDim tree.bipartition = j+1
  slots : Fin k → tree.Slots
  colors : ∀ i, (slots i).val.2 = d i
  distinct : Function.Injective slots

/-- Definition 7.42. Marked color-preserving isomorphism on the representatives. -/
def relation (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) : Setoid (Data j d) where
  r A B := marked B.tree B.slots ∈ MarkedCIsom (marked A.tree A.slots)
  iseqv := by
    constructor
    · intro A
      exact (marked_iff _ _).mpr ⟨1,fun _ => rfl⟩
    · intro A B h
      obtain ⟨e,he⟩ := (marked_iff _ _).mp h
      apply (marked_iff _ _).mpr
      refine ⟨e.symm, fun i => ?_⟩
      rw [←he i]
      exact Subtype.ext (Prod.ext (e.sink.symm_apply_apply _) rfl)
    · intro A B C h g
      obtain ⟨e,he⟩ := (marked_iff _ _).mp h
      obtain ⟨f,hf⟩ := (marked_iff _ _).mp g
      refine (marked_iff _ _).mpr ⟨e.trans f,fun i => ?_⟩
      change slotEquiv f (slotEquiv e (A.slots i)) = _
      rw [he,hf]

/-- Definition 7.42. The quotient by marked color-preserving isomorphisms. -/
abbrev Classes (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) := Quotient (relation j d)

@[reducible] def tableTree {I J : Type} [Fintype I] [Fintype J] (M : SaturatedTable I J) :
    Tree where
  Source := I
  Sink := J
  incidence := Incidence M.val
  tree := M.property.1
  source_degree i := by simpa only [Nat.card_eq_fintype_card] using M.property.2 i
  color a := (coloring M.val).color a.val.1 a.val.2 a.property
  proper_source i j l h h' hn hc :=
    hn (congrArg Subtype.val ((coloring M.val).at_source i
      (a₁ := ⟨j,h⟩) (a₂ := ⟨l,h'⟩) hc))
  proper_sink i l j h h' hn hc :=
    hn (congrArg Subtype.val ((coloring M.val).at_sink j
      (a₁ := ⟨i,h⟩) (a₂ := ⟨l,h'⟩) hc))

abbrev Tables (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) :=
  SlotObject (Fin (j+1)) (Fin (2*(j+1)+1)) d

def realize (hj : 1 ≤ j) (M : Tables j d) : Data j d where
  tree := tableTree M.1
  source := by
    have h : 2 ≤ Fintype.card (tableTree M.1).Source := by
      change 2 ≤ Fintype.card (Fin (j+1))
      rw [Fintype.card_fin]
      omega
    exact ((tableTree M.1).zs_stable h).1.trans (by
      change Fintype.card (Fin (j+1)) - 1 = j
      simp)
  sink := (tableTree M.1).zs_dimensions.2.trans (Fintype.card_fin _)
  slots := M.2.val
  colors := M.2.property.1
  distinct := M.2.property.2

def realizeClass (hj : 1 ≤ j) (d : Fin k → Fin 3) : MarkClass j d → Classes j d :=
  Quotient.map (realize hj) (fun _ _ h => (marked_iff _ _).mpr h)

/-- Every permitted underlying tree admits labels of the prescribed finite sizes. -/
theorem finite_labels (A : Data j d) :
    ∃ M : SaturatedTable (Fin (j+1)) (Fin (2*(j+1)+1)),
      Nonempty (ColoredIso A.tree.incidenceColors (coloring M.val)) := by
  let T := A.tree
  let C := T.incidenceColors
  let B : SaturatedTable T.Source T.Sink := ⟨ofColoring C,
    (ofColoringIso C).graphIso.isTree_iff.mp T.tree, fun i =>
      ((ofColoringIso C).source_degree i).trans (T.three_neighbors i)⟩
  have hs : Fintype.card T.Source = j+1 := T.zs_dimensions.2.symm.trans A.sink
  have ht := KroneckerSaturatedTreeDimensions.saturated_tree_sink_count
    T.incidence T.tree T.three_neighbors
  rw [hs] at ht
  let s := Fintype.equivFinOfCardEq hs
  let t := Fintype.equivFinOfCardEq ht
  exact ⟨transportSaturated B s t, ⟨(ofColoringIso C).trans (transportIso B.val s t)⟩⟩

/-- Definition 7.42 on arbitrary finite trees, modulo marked linear isomorphism. -/
def markClassEquiv (hj : 1 ≤ j) (d : Fin k → Fin 3) : MarkClass j d ≃ Classes j d := by
  apply Equiv.ofBijective (realizeClass hj d)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ M =>
      induction y using Quotient.inductionOn with
      | _ N =>
        intro h
        have he : marked (realize hj N).tree (realize hj N).slots ∈
            MarkedCIsom (marked (realize hj M).tree (realize hj M).slots) :=
          Quotient.exact h
        exact Quotient.sound ((marked_iff _ _).mp he)
  · intro y
    induction y using Quotient.inductionOn with
    | _ A =>
      obtain ⟨M,⟨e⟩⟩ := finite_labels A
      let f := retainedIso e
      let N : Tables j d := ⟨M,slotEquiv f ∘ A.slots,A.colors,
        (slotEquiv f).injective.comp A.distinct⟩
      refine ⟨Quotient.mk _ N, Eq.symm ?_⟩
      change Quotient.mk (relation j d) A = Quotient.mk _ (realize hj N)
      exact Quotient.sound ((marked_iff _ _).mpr ⟨f,fun _ => rfl⟩)

/-- Lemma 7.51. Identification of the marked representation count with its finite table count. -/
theorem markCount_eq (hj : 1 ≤ j) (d : Fin k → Fin 3) :
    MarkCount j d = Nat.card (Classes j d) :=
  Nat.card_congr (markClassEquiv hj d)

/-- Precompose an arbitrary marked isomorphism with the coordinate
permutation of the zero-sum spaces. The target need not be a tree. -/
private theorem pull_marked (e : SupportIso T U) (m : Fin k → T.Slots)
    (n : Fin k → U.Slots) (hm : ∀ i, slotEquiv e (m i) = n i) :
    MarkedCIsom (marked U n) ⊆ MarkedCIsom (marked T m) := by
  rintro X ⟨g,hg,gm⟩
  let f := relabelZS e
  let a : ColoredRepresentationIso T.ZS X.representation := {
    coloredIso := f.coloredIso.trans g.coloredIso
    representationIso := {
      vertexIso := fun v => (f.representationIso.vertexIso v).trans
        (g.representationIso.vertexIso (f.coloredIso.quiverIso.vertexEquiv v))
      commutes := by
        rintro ⟨⟨s,i⟩,h⟩
        let b : T.Q.1.Edge := ⟨(s,i),h⟩
        let c := f.coloredIso.quiverIso.arrowEquiv b
        apply LinearMap.ext
        intro x
        have h₁ := LinearMap.congr_fun (f.representationIso.commutes b) x
        have h₂ := LinearMap.congr_fun (g.representationIso.commutes c)
          (f.representationIso.vertexIso (T.Q.1.source b) x)
        exact (congrArg (g.representationIso.vertexIso (U.Q.1.target c)) h₁).trans h₂ } }
  refine ⟨a,?_,fun i => ?_⟩
  · have hf : T.bipartition.Iso U.bipartition (relabelQuiver e).quiverIso := by
      constructor <;> intro v <;> cases v <;>
        simp [bipartition,relabelQuiver,Set.mem_range]
    exact ⟨fun v => (hg.1 _).trans (hf.1 v),fun v => (hg.2 _).trans (hf.2 v)⟩
  · exact (congrArg (fun z : U.Slots =>
      (g.coloredIso.quiverIso.vertexEquiv (.inr z.val.1),z.val.2)) (hm i)).trans (gm i)

/-- Lemma 7.49(2). Transport arbitrary ordered markings, allowing the
same slot at several positions. The induced slot map is a bijection. -/
theorem ordered_marking_transport (q : T.Q.Iso U.Q)
    (hq : T.bipartition.Iso U.bipartition q.quiverIso)
    (m : Fin k → T.Slots) :
    ∃ n : Fin k → U.Slots, (Function.Injective m → Function.Injective n) ∧
      (∀ i, (marked U n).marking i =
        (q.quiverIso.vertexEquiv ((marked T m).marking i).1,((marked T m).marking i).2)) ∧
      MarkedCIsom (marked T m) = MarkedCIsom (marked U n) := by
  obtain ⟨e,he⟩ := recover (T:=T) (U:=U) q hq
  let n := slotEquiv e ∘ m
  refine ⟨n,fun hm => (slotEquiv e).injective.comp hm,fun i => ?_,Set.Subset.antisymm ?_ ?_⟩
  · exact Prod.ext (he (m i).val.1).symm rfl
  · exact pull_marked e.symm n m (fun i => (slotEquiv e).symm_apply_apply (m i))
  · exact pull_marked e m n (fun _ => rfl)

/-- Lemma 7.49(2) specialized to the distinct marks of Definition 7.42. -/
theorem marked_class_transport (q : T.Q.Iso U.Q)
    (hq : T.bipartition.Iso U.bipartition q.quiverIso)
    (m : Fin k → T.Slots) (hm : Function.Injective m) :
    ∃ n : Fin k → U.Slots, Function.Injective n ∧
      (∀ i, (marked U n).marking i =
        (q.quiverIso.vertexEquiv ((marked T m).marking i).1,((marked T m).marking i).2)) ∧
      MarkedCIsom (marked T m) = MarkedCIsom (marked U n) := by
  obtain ⟨n,hn,hq',he⟩ := ordered_marking_transport (T:=T) (U:=U) q hq m
  exact ⟨n,hn hm,hq',he⟩

end KroneckerMarkedRepresentationClasses
