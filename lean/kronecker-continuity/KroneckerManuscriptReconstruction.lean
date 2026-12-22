import Mathlib.NumberTheory.DiophantineApproximation.Basic
import KroneckerMarkedRepresentationClasses
import KroneckerManuscriptAdmissiblePairs

/-! Approximation in Lemma 6.6, reconstruction of ordered markings in
Lemma 7.50 and the two marked-count estimates of Lemma 7.53. -/

noncomputable section
set_option autoImplicit false

namespace KroneckerManuscriptApproximation

open Set

/-- Lemma 6.6 (`lem:irrational-approximation`, p. 91). The denominator of
a positive reduced approximant can exceed the prescribed threshold. -/
theorem irrational_approximation (r η : ℝ) (hr : 1 < r) (hi : Irrational r)
    (_hη : 0 < η) (_hη' : η < 1 / 4) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
      20 / η < (q : ℝ) ∧ |r - (p : ℝ) / q| < 1 / (q : ℝ)^2 := by
  let S := {x : ℚ | |r - x| < 1 / (x.den : ℝ)^2}
  have bounds (x : ℚ) (hx : x ∈ S) :
      0 < (x.num : ℝ) ∧ (x.num : ℝ) < (r + 1) * x.den := by
    have hd : (1 : ℝ) ≤ x.den := by exact_mod_cast (show 1 ≤ x.den from x.pos)
    have hd' : (0 : ℝ) < x.den := lt_of_lt_of_le zero_lt_one hd
    have hs : (1 : ℝ) ≤ (x.den : ℝ)^2 := by nlinarith
    have h1 : (1 : ℝ) / (x.den : ℝ)^2 ≤ 1 := by
      apply (div_le_iff₀ (pow_pos hd' 2)).mpr
      rw [one_mul]
      exact hs
    have hx' : |r - (x : ℝ)| < 1 / (x.den : ℝ)^2 := hx
    have h : |r - (x : ℝ)| < 1 := hx'.trans_le h1
    rw [Rat.cast_def, abs_lt] at h
    have hp : 0 < (x.num : ℝ) / x.den := by linarith
    exact ⟨by simpa using (lt_div_iff₀ hd').mp hp,
      (div_lt_iff₀ hd').mp (by linarith)⟩
  have exists_large : ∃ x ∈ S, 20 / η < (x.den : ℝ) := by
    by_contra hex
    have h (x : ℚ) (hx : x ∈ S) : (x.den : ℝ) ≤ 20 / η := le_of_not_gt fun hq => hex ⟨x,hx,hq⟩
    apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi
    let f : ℚ → ℤ × ℕ := fun x => (x.num, x.den)
    have hinj : Function.Injective f := by
      intro a b hab
      simp only [f, Prod.mk_inj] at hab
      rw [← Rat.num_div_den a, ← Rat.num_div_den b, hab.1, hab.2]
    obtain ⟨N,hN⟩ := exists_nat_gt (20 / η)
    obtain ⟨M,hM⟩ := exists_nat_gt ((r + 1) * (20 / η))
    have hsub : f '' S ⊆ Icc (0 : ℤ) (M : ℤ) ×ˢ Icc (0 : ℕ) N := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨hp,hu⟩ := bounds x hx
      have hd := h x hx
      have hm := (hu.trans_le (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ r + 1))).trans hM
      change x.num ∈ Icc (0 : ℤ) (M : ℤ) ∧ x.den ∈ Icc (0 : ℕ) N
      exact ⟨⟨by exact_mod_cast hp.le, by exact_mod_cast hm.le⟩,
        ⟨Nat.zero_le _, by exact_mod_cast (hd.trans_lt hN).le⟩⟩
    exact (((finite_Icc _ _).prod (finite_Icc _ _)).subset hsub).of_finite_image hinj.injOn
  obtain ⟨x,hx,hq⟩ := exists_large
  have hp : 0 < x.num := by exact_mod_cast (bounds x hx).1
  have he : (x.num.natAbs : ℝ) = (x.num : ℝ) := by
    have hn : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hp.le
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hn
  refine ⟨x.num.natAbs, x.den, Int.natAbs_pos.mpr hp.ne', x.pos, x.reduced, hq, ?_⟩
  rw [he, ← Rat.cast_def]
  exact hx

end KroneckerManuscriptApproximation

namespace KroneckerMarkedRepresentationClasses

open KroneckerManuscriptMarkedClasses

/-- Lemma 7.50 (`lem:marked-tree-reconstruction`, p. 133), Claim 1.
The sink dimension recovers the number of original sources. -/
theorem marked_tree_dimensions (T : Tree) (j : ℕ) (hj : 1 ≤ j) :
    Fintype.card T.Source = j + 1 ↔
      (T.ZS.SrcDim T.bipartition, T.ZS.SnkDim T.bipartition) = (j, j + 1) := by
  constructor
  · intro h
    have hs := (T.zs_stable (by omega)).1
    exact Prod.ext (hs.trans (by simp [h])) (T.zs_dimensions.2.trans h)
  · intro h
    exact T.zs_dimensions.2.symm.trans (congrArg Prod.snd h)

/-- Lemma 7.50 (`lem:marked-tree-reconstruction`, p. 133), Claim 2 on fixed carriers.
The two finite sets label the vertices. Inverting the slot equivalence
retains the order and prescribed colors of all marks, including two
slots at one vertex. The construction works for any tuple length. -/
def marked_tree_reconstruction {j k : ℕ} (hj : 1 ≤ j) (d : Fin k → Fin 3) :
    LeafClass (Fin (j+1)) (Fin (2*(j+1)+1)) d ≃ Classes j d :=
  (slotClassEquiv (I := Fin (j+1)) (J := Fin (2*(j+1)+1)) d).symm.trans
    (markClassEquiv hj d)

open KroneckerManuscriptQuiverDefinitions KroneckerColoredIncidenceIso
open KroneckerRetainedVacantSlots KroneckerSlotIsoTransport
open KroneckerRetainedIsoTransport KroneckerColoredLeafTransport
open KroneckerReflectionNaturality KroneckerSaturatedTreeDimensions
open Graph.ColoredSourceTrivalentTree
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

abbrev Leaves (T : Tree) := {b : T.Sink // Fintype.card {a // T.incidence a b} = 1}

def leafMap (T : Tree) : T.Slots ≃ Leaves T :=
  actualSlotLeafEquiv T.incidenceColors T.three_neighbors

/-- The domain of Lemma 7.50(2) before passage to isomorphism classes.
The tree can have any finite source and sink types. -/
structure OrderedLeaves (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) where
  tree : Tree
  size : Fintype.card tree.Source = j+1
  leaves : Fin k → Leaves tree
  distinct : Function.Injective leaves
  colors : ∀ i a (h : tree.incidence a (leaves i).val),
    tree.incidenceColors.color a (leaves i).val h = d i

variable {j k : ℕ} {d : Fin k → Fin 3}

def OrderedLeaves.slot (A : OrderedLeaves j d) (i : Fin k) : A.tree.Slots :=
  (leafMap A.tree).symm (A.leaves i)

/-- At position i the image slot is the unique neighbor with color dᵢ. -/
theorem OrderedLeaves.slot_spec (A : OrderedLeaves j d) (i : Fin k) :
    (∀ a, A.tree.incidence a (A.leaves i).val ↔ a = (A.slot i).val.1) ∧
      (A.slot i).val.2 = d i := by
  have hl : leafMap A.tree (A.slot i) = A.leaves i := Equiv.apply_symm_apply _ _
  have he (a : A.tree.Source) :
      A.tree.incidence a (A.leaves i).val ↔ a = (A.slot i).val.1 := by
    rw [← hl]
    exact actual_slot_leaf_incidence A.tree.incidenceColors A.tree.three_neighbors (A.slot i) a
  refine ⟨he,?_⟩
  have hc := A.colors i (A.slot i).val.1
  rw [← hl] at hc
  have h := (actual_slot_leaf_incidence A.tree.incidenceColors
    A.tree.three_neighbors (A.slot i) (A.slot i).val.1).mpr rfl
  exact (actual_slot_leaf_color A.tree.incidenceColors
    A.tree.three_neighbors (A.slot i) h).symm.trans (hc h)

def OrderedLeaves.reflect (A : OrderedLeaves j d) (hj : 1 ≤ j) : Data j d where
  tree := A.tree
  source := (Prod.mk.inj ((marked_tree_dimensions A.tree j hj).mp A.size)).1
  sink := (Prod.mk.inj ((marked_tree_dimensions A.tree j hj).mp A.size)).2
  slots := A.slot
  colors i := (A.slot_spec i).2
  distinct := (leafMap A.tree).symm.injective.comp A.distinct

/-- Lemma 7.50. The isomorphism relation on colored trees with ordered leaves. -/
def orderedLeafRelation (j : ℕ) (d : Fin k → Fin 3) : Setoid (OrderedLeaves j d) where
  r A B := ∃ e : ColoredIso A.tree.incidenceColors B.tree.incidenceColors,
    ∀ i, e.sink (A.leaves i).val = (B.leaves i).val
  iseqv := by
    constructor
    · exact fun _ => ⟨1,fun _ => rfl⟩
    · rintro A B ⟨e,h⟩
      refine ⟨e.symm,fun i => ?_⟩
      rw [← h i]
      exact e.sink.symm_apply_apply _
    · rintro A B C ⟨e,h⟩ ⟨f,g⟩
      exact ⟨e.trans f,fun i => (congrArg f.sink (h i)).trans (g i)⟩

private theorem all_sinks (A : OrderedLeaves j d) (b : A.tree.Sink) :
    0 < Fintype.card {i // A.tree.incidence i b} := by
  let : Nonempty A.tree.Source := Fintype.card_pos_iff.mp (by rw [A.size]; omega)
  let : Nonempty A.tree.Sink := ⟨b⟩
  exact saturated_sink_degree_positive _ A.tree.tree b

theorem orderedLeaves_iff (hj : 1 ≤ j) (A B : OrderedLeaves j d) :
    orderedLeafRelation j d A B ↔ relation j d (A.reflect hj) (B.reflect hj) := by
  change _ ↔ marked B.tree B.slot ∈ MarkedCIsom (marked A.tree A.slot)
  rw [marked_iff]
  have transport (e : ColoredIso A.tree.incidenceColors B.tree.incidenceColors) (i : Fin k) :
      slotEquiv (retainedIso e) (A.slot i) = B.slot i ↔
      e.sink (A.leaves i).val = (B.leaves i).val := by
    rw [← (leafMap B.tree).injective.eq_iff]
    have he : leafMap B.tree (slotEquiv (retainedIso e) (A.slot i)) =
        leafEquiv e (leafMap A.tree (A.slot i)) :=
      slot_leaf_natural A.tree.three_neighbors B.tree.three_neighbors e _
    rw [he]
    simp only [OrderedLeaves.slot,Equiv.apply_symm_apply]
    exact Subtype.ext_iff
  constructor
  · rintro ⟨e,h⟩
    exact ⟨retainedIso e,fun i => (transport e i).mpr (h i)⟩
  · rintro ⟨e,h⟩
    obtain ⟨f,rfl⟩ := (reflectionIsoEquiv (C:=A.tree.incidenceColors)
      (C':=B.tree.incidenceColors) A.tree.three_neighbors B.tree.three_neighbors
      (all_sinks A) (all_sinks B)).surjective e
    exact ⟨f,fun i => (transport f i).mp (h i)⟩

def leavesOfData (A : Data j d) : OrderedLeaves j d where
  tree := A.tree
  size := A.tree.zs_dimensions.2.symm.trans A.sink
  leaves := leafMap A.tree ∘ A.slots
  distinct := (leafMap A.tree).injective.comp A.distinct
  colors i a h := by
    have ha := (actual_slot_leaf_incidence A.tree.incidenceColors
      A.tree.three_neighbors (A.slots i) a).mp h
    subst a
    exact (actual_slot_leaf_color A.tree.incidenceColors
      A.tree.three_neighbors (A.slots i) h).trans (A.colors i)

/-- Lemma 7.50(2) on arbitrary finite carriers, with the map on representatives
given by OrderedLeaves.reflect and the neighbor formula in slot_spec. -/
def orderedLeavesEquiv (hj : 1 ≤ j) (d : Fin k → Fin 3) :
    Quotient (orderedLeafRelation j d) ≃ Classes j d := by
  let f : Quotient (orderedLeafRelation j d) → Classes j d :=
    Quotient.map (fun A => A.reflect hj) (fun A B => (orderedLeaves_iff hj A B).mp)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ A =>
      induction y using Quotient.inductionOn with
      | _ B =>
        intro h
        exact Quotient.sound ((orderedLeaves_iff hj A B).mpr (Quotient.exact h))
  · intro y
    induction y using Quotient.inductionOn with
    | _ A =>
      refine ⟨Quotient.mk _ (leavesOfData A),?_⟩
      change Quotient.mk (relation j d) ((leavesOfData A).reflect hj) = Quotient.mk _ A
      apply Quotient.sound
      change marked A.tree A.slots ∈ MarkedCIsom
        (marked A.tree ((leafMap A.tree).symm ∘ (leafMap A.tree ∘ A.slots)))
      exact (marked_iff _ _).mpr ⟨(1 : SupportIso A.tree A.tree),fun i => by
        change (leafMap A.tree).symm (leafMap A.tree (A.slots i)) = A.slots i
        exact Equiv.symm_apply_apply _ _⟩

/-- The choice of finite labels in the enumerator recovers the same classes. -/
def forgetLeafLabels (hj : 1 ≤ j) (d : Fin k → Fin 3) :
    LeafClass (Fin (j+1)) (Fin (2*(j+1)+1)) d ≃ Quotient (orderedLeafRelation j d) :=
  (marked_tree_reconstruction hj d).trans (orderedLeavesEquiv hj d).symm

theorem forgetLeafLabels_commutes (hj : 1 ≤ j) (d : Fin k → Fin 3)
    (x : LeafClass (Fin (j+1)) (Fin (2*(j+1)+1)) d) :
    orderedLeavesEquiv hj d (forgetLeafLabels hj d x) = marked_tree_reconstruction hj d x :=
  Equiv.apply_symm_apply _ _

end KroneckerMarkedRepresentationClasses

namespace KroneckerManuscriptAdmissiblePairs
open KroneckerManuscriptMarkedCounts
open KroneckerReflectedSingleSlotCounts KroneckerReflectedPairSlotCounts

/-- Lemma 7.53 (`lem:slot-bounds`, p. 137). One positive pair `A, B`
works for all colors and all `j ≥ 256` for the single mark and the ordered
pair of distinct marks of the same color. -/
theorem marked_counts_admissible :
    ∃ A B : ℝ, ∀ d : Fin 3, Admissible
      (fun j => (MarkCount j (fun _ : Fin 1 => d) : ℝ))
      (fun j => (MarkCount j (fun _ : Fin 2 => d) : ℝ)) 256 A B := by
  obtain ⟨A,hA,ha⟩ := reflected_single_slot_uniform_lower
  obtain ⟨B,hB,hb⟩ := reflected_pair_slot_uniform_lower
  refine ⟨A,B,fun d => ⟨hA,hB,?_,?_⟩⟩
  · intro j hj
    change 256 ≤ j at hj
    simp only [MarkCount_one_eq_P]
    exact ha j (by omega) d
  · intro j hj
    change 256 ≤ j at hj
    simp only [MarkCount_two_eq_Qeq]
    exact hb j (by omega) d d

end KroneckerManuscriptAdmissiblePairs
