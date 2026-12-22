import KroneckerManuscriptExplicitNotation
import KroneckerActualBranchLinearization

/-!
# Ordered vacant slots and color relabeling

The tuple d : Fin k → Fin 3 prescribes the color of every mark. SlotObject requires distinct
slots, and SlotClass quotients by isomorphisms preserving every ordered mark. Reflection
identifies slots with leaf marks; color relabeling descends through this equivalence to Phi.

PDF references:
- Definition 7.42 (`def:marked-block-counts`, p. 123)
- Lemma 7.43 (`lem:marked-count-colors`, p. 124)
-/

noncomputable section
set_option autoImplicit false

namespace KroneckerManuscriptMarkedClasses
open KroneckerFiniteColoredTables KroneckerSaturatedTableAction
open KroneckerTableLeafMarks KroneckerColoredIncidenceIso
open KroneckerTreeColorPermutations KroneckerTableIsomorphisms
open KroneckerReflectedSingleSlotCounts KroneckerReflectedPairSlotCounts
open KroneckerRetainedVacantSlots KroneckerRetainedBlockSupport
open KroneckerSlotIsoTransport KroneckerReflectedMarkedIsomorphisms
open KroneckerSaturatedTreeDimensions
attribute [local instance] Classical.propDecidable

variable {I J : Type} [Fintype I] [Fintype J] {k : ℕ}

/-! ## Leaf marks before reflection -/
abbrev LeafObject (I J : Type) [Fintype I] [Fintype J] {k : ℕ}
    (d : Fin k → Fin 3) :=
  {M : SaturatedTable I J × (Fin k → J) //
    (∀ i, LeafMark M.1.1 (d i) (M.2 i)) ∧ Function.Injective M.2}

def leafSetoid (I J : Type) [Fintype I] [Fintype J] {k : ℕ}
    (d : Fin k → Fin 3) : Setoid (LeafObject I J d) where
  r M N := ∃ e : ColoredIso (coloring M.1.1.1) (coloring N.1.1.1),
    ∀ i, e.sink (M.1.2 i) = N.1.2 i
  iseqv := by
    constructor
    · intro M
      exact ⟨1,fun _ => rfl⟩
    · rintro M N ⟨e,he⟩
      refine ⟨e.symm,fun i => ?_⟩
      change e.sink.symm (N.1.2 i) = M.1.2 i
      rw [←he i,Equiv.symm_apply_apply]
    · rintro M N P ⟨e,he⟩ ⟨f,hf⟩
      exact ⟨e.trans f,fun i => (congrArg f.sink (he i)).trans (hf i)⟩

abbrev LeafClass (I J : Type) [Fintype I] [Fintype J] {k : ℕ}
    (d : Fin k → Fin 3) := Quotient (leafSetoid I J d)

def recolorLeaf (σ : Equiv.Perm (Fin 3)) (d : Fin k → Fin 3)
    (M : LeafObject I J d) : LeafObject I J (σ ∘ d) :=
  ⟨(recolorTree σ M.1.1,M.1.2),
    (fun i => (recolor_leaf_mark σ M.1.1.1 (d i) (M.1.2 i)).mpr (M.2.1 i)),M.2.2⟩

def leafColorEquiv (σ : Equiv.Perm (Fin 3)) (d : Fin k → Fin 3) :
    LeafObject I J d ≃ LeafObject I J (σ ∘ d) where
  toFun := recolorLeaf σ d
  invFun N :=
    ⟨(recolorTree σ.symm N.1.1,N.1.2),
      (fun i => by
        have h := (recolor_leaf_mark σ.symm N.1.1.1 (σ (d i)) (N.1.2 i)).mpr (N.2.1 i)
        simpa only [recolorTree,Equiv.symm_apply_apply] using h),N.2.2⟩
  left_inv M := Subtype.ext (Prod.ext ((recolorTreeEquiv σ).symm_apply_apply M.1.1) rfl)
  right_inv N := Subtype.ext (Prod.ext ((recolorTreeEquiv σ).apply_symm_apply N.1.1) rfl)

def recolorIso (σ : Equiv.Perm (Fin 3)) {T U : ColoredTable I J}
    (e : ColoredIso (coloring T) (coloring U)) :
    ColoredIso (coloring (recolor σ T)) (coloring (recolor σ U)) :=
  isoOfCode _ _ e.source e.sink (fun i j =>
    congrArg (Option.map σ) (iso_preserves_code T U e i j))

def uncolorIso (σ : Equiv.Perm (Fin 3)) {T U : ColoredTable I J}
    (e : ColoredIso (coloring (recolor σ T)) (coloring (recolor σ U))) :
    ColoredIso (coloring T) (coloring U) :=
  isoOfCode _ _ e.source e.sink (fun i j =>
    Option.map_injective σ.injective (iso_preserves_code (recolor σ T) (recolor σ U) e i j))

theorem recolor_leaf_relation (σ : Equiv.Perm (Fin 3)) (d : Fin k → Fin 3)
    (M N : LeafObject I J d) :
    leafSetoid I J d M N ↔ leafSetoid I J (σ ∘ d) (recolorLeaf σ d M) (recolorLeaf σ d N) := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨recolorIso σ e,he⟩
  · rintro ⟨e,he⟩
    exact ⟨uncolorIso σ e,he⟩

def leafClassColorEquiv (σ : Equiv.Perm (Fin 3)) (d : Fin k → Fin 3) :
    LeafClass I J d ≃ LeafClass I J (σ ∘ d) :=
  Quotient.congr (leafColorEquiv σ d) (recolor_leaf_relation σ d)

/-! ## Ordered vacant slots after reflection -/

/-- The tuple of slots has the prescribed colors and is injective.
Two marks may share a vertex when their colors differ. -/
abbrev SlotObject (I J : Type) [Fintype I] [Fintype J] {k : ℕ}
    (d : Fin k → Fin 3) :=
  Σ T : SaturatedTable I J,
    {p : Fin k → ReflectedSlot T // (∀ i, (p i).1.2 = d i) ∧ Function.Injective p}

/-- The equivalence relation fixes every position in the ordered tuple.
The witnessing isomorphism preserves colors; color relabeling is a separate map. -/
def slotSetoid (I J : Type) [Fintype I] [Fintype J] {k : ℕ}
    (d : Fin k → Fin 3) : Setoid (SlotObject I J d) where
  r M N := ∃ e : ColoredIso (retainedColoring (coloring M.1.1))
      (retainedColoring (coloring N.1.1)), ∀ i, slotEquiv e (M.2.1 i) = N.2.1 i
  iseqv := by
    constructor
    · intro M
      exact ⟨1,fun _ => rfl⟩
    · rintro M N ⟨e,he⟩
      refine ⟨e.symm,fun i => ?_⟩
      rw [←he i]
      apply Subtype.ext
      exact Prod.ext (e.sink.symm_apply_apply _) rfl
    · rintro M N P ⟨e,he⟩ ⟨f,hf⟩
      refine ⟨e.trans f,fun i => ?_⟩
      change slotEquiv f (slotEquiv e (M.2.1 i)) = P.2.1 i
      rw [he i,hf i]

abbrev SlotClass (I J : Type) [Fintype I] [Fintype J] {k : ℕ}
    (d : Fin k → Fin 3) := Quotient (slotSetoid I J d)

def leafVertex (T : SaturatedTable I J) (p : ReflectedSlot T) : J :=
  (actualSlotLeafEquiv (coloring T.1) T.2.2 p).1

theorem leafVertex_injective (T : SaturatedTable I J) : Function.Injective (leafVertex T) :=
  Subtype.val_injective.comp (actualSlotLeafEquiv (coloring T.1) T.2.2).injective

@[simp] theorem slotMarkEquiv_vertex (T : SaturatedTable I J) (d : Fin 3)
    (p : {p : ReflectedSlot T // p.1.2 = d}) :
    (slotMarkEquiv T d p).1 = leafVertex T p.1 := rfl

@[simp] theorem slotMarkEquiv_symm_vertex (T : SaturatedTable I J) (d : Fin 3)
    (v : {v : J // LeafMark T.1 d v}) :
    leafVertex T ((slotMarkEquiv T d).symm v).1 = v.1 :=
  congrArg Subtype.val ((slotMarkEquiv T d).apply_symm_apply v)

/-- Reflect each vacant slot to its corresponding leaf. The inverse uses
`slotMarkEquiv.symm` at every tuple position; injectivity preserves distinctness. -/
def slotObjectEquiv (d : Fin k → Fin 3) : SlotObject I J d ≃ LeafObject I J d where
  toFun M :=
    ⟨(M.1,fun i => leafVertex M.1 (M.2.1 i)),
      (fun i => (slotMarkEquiv M.1 (d i) ⟨M.2.1 i,M.2.2.1 i⟩).2),
      (leafVertex_injective M.1).comp M.2.2.2⟩
  invFun N :=
    ⟨N.1.1,⟨fun i => ((slotMarkEquiv N.1.1 (d i)).symm ⟨N.1.2 i,N.2.1 i⟩).1,
      (fun i => ((slotMarkEquiv N.1.1 (d i)).symm ⟨N.1.2 i,N.2.1 i⟩).2),by
        intro i h he
        apply N.2.2
        have hv := congrArg (leafVertex N.1.1) he
        simpa only [slotMarkEquiv_symm_vertex] using hv⟩⟩
  left_inv M := by
    rcases M with ⟨T,p,hc,hi⟩
    apply congrArg (fun s => (⟨T,s⟩ : SlotObject I J d))
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((slotMarkEquiv T (d i)).symm_apply_apply ⟨p i,hc i⟩)
  right_inv N := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      exact slotMarkEquiv_symm_vertex N.1.1 (d i) ⟨N.1.2 i,N.2.1 i⟩

variable [Nonempty I] [Nonempty J]

theorem slot_relation_iff (d : Fin k → Fin 3) (M N : SlotObject I J d) :
    slotSetoid I J d M N ↔ leafSetoid I J d (slotObjectEquiv d M) (slotObjectEquiv d N) :=
  marked_reflection_isomorphism_iff M.1.2.2 N.1.2.2
    (saturated_sink_degree_positive _ M.1.2.1) (saturated_sink_degree_positive _ N.1.2.1)
    M.2.1 N.2.1

/-- Descend the slot-to-leaf equivalence to isomorphism classes using
`slot_relation_iff`. -/
def slotClassEquiv (d : Fin k → Fin 3) : SlotClass I J d ≃ LeafClass I J d :=
  Quotient.congr (slotObjectEquiv d) (slot_relation_iff d)

/-- Reflect to leaf marks, apply the color permutation, and reflect back.
This composition supplies both directions of the bijection in Lemma 7.43 (`lem:marked-count-colors`, p. 124). -/
def slotClassColorEquiv (σ : Equiv.Perm (Fin 3)) (d : Fin k → Fin 3) :
    SlotClass I J d ≃ SlotClass I J (σ ∘ d) :=
  (slotClassEquiv d).trans ((leafClassColorEquiv σ d).trans ((slotClassEquiv (σ ∘ d)).symm))

theorem slotClassColorEquiv_mk (σ : Equiv.Perm (Fin 3)) (d : Fin k → Fin 3)
    (M : SlotObject I J d) :
    slotClassColorEquiv σ d (Quotient.mk _ M) =
      Quotient.mk _ ((slotObjectEquiv (σ ∘ d)).symm
        (recolorLeaf σ d (slotObjectEquiv d M))) := rfl


/-- Finite tuples of slots use the same one-mark quotient as `SingleSlotClass`. -/
def oneObjectEquiv (d : Fin 1 → Fin 3) :
    SlotObject I J d ≃ SingleSlotObject I J (d 0) where
  toFun M := ⟨M.1,⟨M.2.1 0,M.2.2.1 0⟩⟩
  invFun N := ⟨N.1,⟨fun _ => N.2.1,
    (fun i => by simpa only [Subsingleton.elim i 0] using N.2.2),
    (fun _ _ _ => Subsingleton.elim _ _)⟩⟩
  left_inv M := by
    rcases M with ⟨T,p,hp⟩
    apply congrArg (fun q => (⟨T,q⟩ : SlotObject I J d))
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
  right_inv N := by rfl

/-- Identify the one-entry tuple quotient with the single-slot count. -/
def oneClassEquiv (d : Fin 1 → Fin 3) :
    SlotClass I J d ≃ SingleSlotClass I J (d 0) :=
  Quotient.congr (oneObjectEquiv d) (by
    intro M N
    constructor
    · rintro ⟨e,he⟩
      exact ⟨e,he 0⟩
    · rintro ⟨e,he⟩
      refine ⟨e,fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact he)

/-- Distinct slots, rather than distinct vertices, define ordered pairs. -/
def twoObjectEquiv (d : Fin 2 → Fin 3) :
    SlotObject I J d ≃ PairSlotObject I J (d 0) (d 1) where
  toFun M := ⟨M.1,⟨(M.2.1 0,M.2.1 1),M.2.2.1 0,M.2.2.1 1,
    fun h => (by decide : (0 : Fin 2) ≠ 1) (M.2.2.2 h)⟩⟩
  invFun N := ⟨N.1,⟨![N.2.1.1,N.2.1.2],
    (by intro i; fin_cases i; exact N.2.2.1; exact N.2.2.2.1),by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (N.2.2.2.2 h)
      · exact False.elim (N.2.2.2.2 h.symm)
      · rfl⟩⟩
  left_inv M := by
    rcases M with ⟨T,p,hp⟩
    apply congrArg (fun q => (⟨T,q⟩ : SlotObject I J d))
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv N := by rfl

/-- Identify the two-entry tuple quotient with the ordered distinct-slot count. -/
def twoClassEquiv (d : Fin 2 → Fin 3) :
    SlotClass I J d ≃ PairSlotClass I J (d 0) (d 1) :=
  Quotient.congr (twoObjectEquiv d) (by
    intro M N
    constructor
    · rintro ⟨e,he⟩
      exact ⟨e,he 0,he 1⟩
    · rintro ⟨e,h0,h1⟩
      refine ⟨e,fun i => ?_⟩
      fin_cases i
      · exact h0
      · exact h1)

instance slotClassFinite (d : Fin k → Fin 3) : Finite (SlotClass I J d) := by
  infer_instance

end KroneckerManuscriptMarkedClasses

namespace KroneckerManuscriptMarkedCounts
open KroneckerManuscriptMarkedClasses

/-! ## The manuscript classes, counts, and relabeling map -/

/-- Definition 7.42 (`def:marked-block-counts`, p. 123): marked classes represented by reflected colored tables.
The PDF uses j ≥ 1 and k ∈ {1,2}; this internal definition also accepts other
natural parameters. The declarations below compare the one- and two-mark counts. -/
abbrev MarkClass (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) :=
  SlotClass (Fin (j+1)) (Fin (2*(j+1)+1)) d

/-- Definition 7.42. The cardinality of MarkClass for the prescribed tuple of colors. -/
def MarkCount (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) : ℕ := Nat.card (MarkClass j d)

/-- The map Φ_σ from Lemma 7.43 (`lem:marked-count-colors`, p. 124). The target tuple is σ ∘ d, and the
inverse is available as `(Phi j d σ).symm`. -/
def Phi (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) (σ : Equiv.Perm (Fin 3)) :
    MarkClass j d ≃ MarkClass j (σ ∘ d) := slotClassColorEquiv σ d

theorem Phi_left_inverse (j : ℕ) {k : ℕ} (d : Fin k → Fin 3)
    (σ : Equiv.Perm (Fin 3)) (A : MarkClass j d) : (Phi j d σ).symm (Phi j d σ A) = A :=
  (Phi j d σ).symm_apply_apply A

theorem Phi_right_inverse (j : ℕ) {k : ℕ} (d : Fin k → Fin 3)
    (σ : Equiv.Perm (Fin 3)) (A : MarkClass j (σ ∘ d)) : Phi j d σ ((Phi j d σ).symm A) = A :=
  (Phi j d σ).apply_symm_apply A

/-- Lemma 7.43 (`lem:marked-count-colors`, p. 124): take cardinalities of the explicit equivalence Φ_σ. -/
theorem MarkCount_relabel (j : ℕ) {k : ℕ} (d : Fin k → Fin 3)
    (σ : Equiv.Perm (Fin 3)) : MarkCount j (σ ∘ d) = MarkCount j d :=
  (Nat.card_congr (Phi j d σ)).symm


theorem MarkCount_one_eq_P (j : ℕ) (d : Fin 1 → Fin 3) :
    MarkCount j d = P j (d 0) := by
  rw [MarkCount,Nat.card_congr (oneClassEquiv d),Nat.card_eq_fintype_card]
  rfl

theorem MarkCount_two_eq_Qne (j : ℕ) (d : Fin 2 → Fin 3) :
    MarkCount j d = Qne j (d 0) (d 1) := by
  rw [MarkCount,Nat.card_congr (twoClassEquiv d),Nat.card_eq_fintype_card]
  rfl

theorem MarkCount_two_eq_Qeq (j : ℕ) (d : Fin 3) :
    MarkCount j (fun _ : Fin 2 => d) = Qeq j d :=
  MarkCount_two_eq_Qne j (fun _ => d)

end KroneckerManuscriptMarkedCounts
