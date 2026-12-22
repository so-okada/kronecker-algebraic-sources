import KroneckerGeometricNodeClaims

/-!
# Nodes in the ambient path

Manuscript references include Lemma 2.27, Lemma 2.28.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
namespace KroneckerNaturalPathGradings
open KroneckerPaperPaths
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerCompatibility (debt debt_step)

variable {P : TNEPath} (g : Grading P) (u v : Edge P)

private theorem ambient_line (a b : Fin (cyclicLength u v)) (hab : a.val ≤ b.val) :
    cyclicLength (cyclicIndex u v a) (cyclicIndex u v b) = b.val+1-a.val := by
  have hu := u.isLt
  have ht := lt_of_lt_of_le b.isLt (cyclicLength_le u v)
  rw [cyclicLength,cyclicIndex_val,cyclicIndex_val]
  by_cases ha : u.val + a.val < P.steps.length <;>
    by_cases hb : u.val + b.val < P.steps.length <;>
      simp only [ha,hb,↓reduceIte] <;> split_ifs <;> omega

private theorem shifted_debt (a : Fin (cyclicLength u v)) (k : ℕ)
    (hk : a.val + k ≤ cyclicLength u v) :
    debt (geometricTrace g) ((cyclicIndex u v a).val+k) - debt (geometricTrace g) (cyclicIndex u v a).val =
    debt (geometricTrace (NERealGrading g u v)) (a.val+k) -
      debt (geometricTrace (NERealGrading g u v)) a.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (by omega)
    have hc : geometricTrace (NERealGrading g u v) (a.val+k) =
        geometricTrace g ((cyclicIndex u v a).val+k) := by
      have he : geometricTrace (NERealGrading g u v) (a.val+k) =
          geometricTrace g (u.val+(a.val+k)) :=
        KroneckerPaperPathGradings.cyclicTrace_at (bounded g) u v _ (by omega)
      have hm (i : ℕ) : geometricTrace g (i % P.steps.length) = geometricTrace g i :=
        KroneckerPaperPathGradings.geometricTrace_mod (bounded g) i
      rw [he,cyclicIndex_mod,←Nat.add_assoc,←hm (u.val+a.val+k),
        ←hm ((u.val+a.val)%P.steps.length+k),Nat.mod_add_mod]
    rw [Nat.add_succ,Nat.add_succ,debt_step,debt_step _ (a.val+k),hc]
    omega

private theorem ambient_direction (a : Edge (NEReal P u v)) :
    (NEReal P u v).steps.get a = P.steps.get (cyclicIndex u v (cyclicRealizationIndex u v a)) := by
  simp [NEReal,cyclicRealization,cyclicRealizationIndex,finCongr]
  rfl

/-- Lemma 2.28, Claim 1(c). Any node in the realization has the same first closing in the ambient cyclic order. -/
theorem ambient_node_endpoint
    (p : Vertical (NEReal P u v) → Horizontal (NEReal P u v))
    (hp : IsHPrecursor (NERealGrading g u v) p)
    (x : Horizontal (NEReal P u v)) (w : Vertical (NEReal P u v))
    (hn : IsNode (NERealGrading g u v) p x w) :
    FirstHShadow g ((edgeEquiv P).symm (cyclicAmbientEdge u v x.val))
      ((edgeEquiv P).symm (cyclicAmbientEdge u v w.val)) := by
  let X := NEReal P u v
  let f := NERealGrading g u v
  let i := (edgeEquiv X).symm x.val
  let j := (edgeEquiv X).symm w.val
  let a := cyclicRealizationIndex u v i
  let b := cyclicRealizationIndex u v j
  let r := cyclicIndex u v a
  let s := cyclicIndex u v b
  have h := (node_indices f p x w).mp hn
  have hv := owner_valid f p hp
  have hij : i.val < j.val := h.start_lt_end hv
  have hab : a.val < b.val := hij
  have hlen : cyclicLength r s = b.val+1-a.val := ambient_line u v a b hab.le
  have hb : b.val < cyclicLength u v := b.isLt
  have hz := firstHShadow_NGrDiff_zero (node_first_shadow f p hp x w hn)
  have hx : P.steps.get r = true := (ambient_direction u v i).symm.trans x.property
  have hw : P.steps.get s = false := (ambient_direction u v j).symm.trans w.property
  simp only [cyclicAmbientEdge,Equiv.symm_apply_apply]
  change FirstHShadow g r s
  refine ⟨hx,(hCloses_iff_NGrDiff_zero g r s).mpr ⟨hw,?_⟩,?_⟩
  · change NGrDiff f (edgeEquiv X i) (edgeEquiv X j) = 0 at hz
    rw [NGrDiff_debt, show i.val+cyclicLength i j = j.val+1 by
      simp only [cyclicLength,ite_eq_left hij.le]; omega] at hz
    rw [NGrDiff_debt]
    have he := shifted_debt g u v a (cyclicLength r s) (by omega)
    rw [show a.val+cyclicLength r s = b.val+1 by omega] at he
    change debt (geometricTrace f) a.val - debt (geometricTrace f) (b.val+1) = 0 at hz
    change debt (geometricTrace g) (r.val+cyclicLength r s) - debt (geometricTrace g) r.val =
      debt (geometricTrace f) (b.val+1) - debt (geometricTrace f) a.val at he
    omega
  · intro t ht
    by_contra hlt
    have hpos := cyclicLength_pos r t
    have hclose := ((hCloses_iff_NGrDiff_zero g r t).mp ht).2
    rw [NGrDiff_debt] at hclose
    let k := a.val+cyclicLength r t
    have hl : a.val < k := by unfold k; omega
    have hu : k ≤ b.val := by unfold k; omega
    have hi := h.horizontal_shadow_prefix hv (k:=k) hl hu
    have he := shifted_debt g u v a (cyclicLength r t) (by omega)
    change debt (geometricTrace g) (r.val+cyclicLength r t) - debt (geometricTrace g) r.val =
      debt (geometricTrace f) k - debt (geometricTrace f) i.val at he
    have hd := KroneckerCyclicIntervalHelpers.debt_interval_counts (geometricTrace f)
      (show i.val ≤ k from hl.le) (show k ≤ X.steps.length from hu.trans j.isLt.le)
    have heq : occurrenceWord f = KroneckerPaperTraceBridge.sample (geometricTrace f)
        X.steps.length := KroneckerBalanceTraceCorrespondence.geometricWord_eq f
    change KroneckerPredecessor.intervalVerticalCount (occurrenceWord f) i.val k <
      KroneckerPredecessor.intervalHorizontalGrade (occurrenceWord f) i.val k at hi
    rw [heq] at hi
    unfold KroneckerPaperTraceBridge.sample at hi
    omega

/-- The endpoint used for a reversed pair is the greatest assigned vertical. -/
theorem node_last_assignment (p : Vertical P → Horizontal P) (hp : IsHPrecursor g p)
    (x : Horizontal P) (w : Vertical P) (hn : IsNode g p x w) :
    IsGreatest {i | ∃ t : Vertical P, p t = x ∧ edgeIndex t.val = i} (edgeIndex w.val) ∧
    NGrDiff g x.val w.val = 0 ∧ edgeIndex x.val < edgeIndex w.val := by
  have hz := firstHShadow_NGrDiff_zero (node_first_shadow g p hp x w hn)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hz
  refine ⟨⟨⟨w,hn.1,rfl⟩,?_⟩,hz,((node_indices g p x w).mp hn).start_lt_end (owner_valid g p hp)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hn.2.2 t ht

/-- The occurrence in the original path of a given edge of the realization. -/
def ambientAt (i : Edge (NEReal P u v)) : Edge P :=
  cyclicIndex u v (cyclicRealizationIndex u v i)

private theorem distinctAt : Function.Injective (ambientAt u v) :=
  (cyclicIndex_injective u v).comp (cyclicRealizationIndex u v).injective

private theorem at_edge (i : Edge (NEReal P u v)) :
    cyclicAmbientEdge u v (edgeEquiv _ i) = edgeEquiv P (ambientAt u v i) := by
  simp only [cyclicAmbientEdge,Equiv.symm_apply_apply,ambientAt]

private theorem by_length {Y : TNEPath} (x y t : Edge Y) :
    edgeEquiv Y t ∈ cyclicNE Y x y ↔ cyclicLength x t ≤ cyclicLength x y := by
  rw [mem_cyclicNE]
  constructor
  · rintro ⟨k,h⟩
    rw [← (edgeEquiv Y).injective h,cyclicLength_prefix]
    exact k.isLt
  · intro h
    have ht := cyclicLength_pos x t
    refine ⟨⟨cyclicLength x t - 1,by omega⟩,?_⟩
    apply congrArg (edgeEquiv Y)
    exact cyclicIndex_last x t

private theorem linear_mem {Y : TNEPath} (i j t : Edge Y) (h : i.val ≤ j.val) :
    edgeEquiv Y t ∈ cyclicNE Y i j ↔ i.val ≤ t.val ∧ t.val ≤ j.val := by
  have hj := j.isLt
  rw [by_length]
  unfold cyclicLength
  split_ifs <;> omega

private theorem mapped_length (i j : Edge (NEReal P u v)) (h : i.val ≤ j.val) :
    cyclicLength (ambientAt u v i) (ambientAt u v j) = j.val+1-i.val :=
  ambient_line u v (cyclicRealizationIndex u v i) (cyclicRealizationIndex u v j) h

/-- Lemma 2.27, Claim 1(b). Positions, directions and grades on every ordered interval. -/
theorem ordered_interval (i j : Edge (NEReal P u v)) (h : i.val ≤ j.val) :
    (cyclicNE _ i j).image (cyclicAmbientEdge u v) =
      cyclicNE P (ambientAt u v i) (ambientAt u v j) ∧
    (∀ t : Edge (NEReal P u v), i.val ≤ t.val → t.val ≤ j.val →
      cyclicLength (ambientAt u v i) (ambientAt u v t) = t.val+1-i.val ∧
      (NEReal P u v).steps.get t = P.steps.get (ambientAt u v t) ∧
      NERealGrading g u v (edgeEquiv _ t) = g (edgeEquiv P (ambientAt u v t))) := by
  constructor
  · apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨t,rfl⟩ := (edgeEquiv _).surjective z
      obtain ⟨ht,ht'⟩ := (linear_mem i j t h).mp hz
      rw [at_edge,by_length,mapped_length u v i j h,mapped_length u v i t ht]
      omega
    · rw [Finset.card_image_of_injective _ (cyclicAmbientEdge_injective u v),
        cyclicNE_card,cyclicNE_card,mapped_length u v i j h]
      simp only [cyclicLength,ite_eq_left h]
      omega
  · intro t ht _
    exact ⟨mapped_length u v i t ht,ambient_direction u v t,congrArg g (at_edge u v t)⟩

private theorem direction_image (i j : Edge (NEReal P u v)) (h : i.val ≤ j.val) (b : Bool) :
    ((cyclicNE _ i j).filter (fun e => (NEReal P u v).steps.get ((edgeEquiv _).symm e) = b)).image
        (cyclicAmbientEdge u v) =
      (cyclicNE P (ambientAt u v i) (ambientAt u v j)).filter
        (fun e => P.steps.get ((edgeEquiv P).symm e) = b) := by
  rw [← (ordered_interval (fun _ : GeomEdge P => 0) u v i j h).1]
  ext e
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨z,⟨hz,hd⟩,rfl⟩
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    simp only [cyclicAmbientEdge,Equiv.symm_apply_apply]
    exact (ambient_direction u v _).symm.trans hd
  · rintro ⟨⟨z,hz,rfl⟩,hd⟩
    simp only [cyclicAmbientEdge,Equiv.symm_apply_apply] at hd
    exact ⟨z,⟨hz,(ambient_direction u v _).trans hd⟩,rfl⟩

/-- Lemma 2.27, Claim 1(c). Both grading differences use the same ordered interval. -/
theorem ordered_differences (i j : Edge (NEReal P u v)) (h : i.val ≤ j.val) :
    NGrDiff g (edgeEquiv P (ambientAt u v i)) (edgeEquiv P (ambientAt u v j)) =
      NGrDiff (NERealGrading g u v) (edgeEquiv _ i) (edgeEquiv _ j) ∧
    EGrDiff g (edgeEquiv P (ambientAt u v i)) (edgeEquiv P (ambientAt u v j)) =
      EGrDiff (NERealGrading g u v) (edgeEquiv _ i) (edgeEquiv _ j) := by
  have he : (cyclicE _ i j).image (cyclicAmbientEdge u v) =
      cyclicE P (ambientAt u v i) (ambientAt u v j) := direction_image u v i j h true
  have hn : (cyclicN _ i j).image (cyclicAmbientEdge u v) =
      cyclicN P (ambientAt u v i) (ambientAt u v j) := direction_image u v i j h false
  have hi := cyclicAmbientEdge_injective u v
  simp only [NGrDiff,EGrDiff,Equiv.symm_apply_apply,←he,←hn,
    Finset.card_image_of_injective _ hi,Finset.sum_image hi.injOn,NERealGrading,Function.comp_apply,
    and_self]

/-- Lemma 2.27, Claim 1(d). The edge correspondence preserves and reflects both witness alternatives. -/
theorem ordered_witnesses (i t j : Edge (NEReal P u v)) (hit : i.val ≤ t.val) (htj : t.val ≤ j.val) :
    (HWitness g (ambientAt u v i) (ambientAt u v j) (ambientAt u v t) ∨
     VWitness g (ambientAt u v i) (ambientAt u v j) (ambientAt u v t)) ↔
    (HWitness (NERealGrading g u v) i j t ∨ VWitness (NERealGrading g u v) i j t) := by
  have hm := (linear_mem i j t (hit.trans htj)).mpr ⟨hit,htj⟩
  have ha : cyclicAmbientEdge u v (edgeEquiv _ t) ∈ (cyclicNE _ i j).image (cyclicAmbientEdge u v) :=
    Finset.mem_image.mpr ⟨_,hm,rfl⟩
  rw [(ordered_interval g u v i j (hit.trans htj)).1,at_edge] at ha
  have hd : (NEReal P u v).steps.get t = P.steps.get (ambientAt u v t) := ambient_direction u v t
  simp only [hWitness_iff_NGrDiff_zero,vWitness_iff_EGrDiff_zero,hm,ha,hd,
    (ordered_differences g u v i t hit).1,(ordered_differences g u v t j htj).2,
    ne_eq,(distinctAt u v).eq_iff]

private theorem complements {Y : TNEPath} (i j : Edge Y) (h : i ≠ j) :
    cyclicLength i j + cyclicLength j i = Y.steps.length + 2 := by
  have he : i.val ≠ j.val := fun e => h (Fin.ext e)
  have hi := i.isLt
  have hj := j.isLt
  unfold cyclicLength
  split_ifs <;> omega

private theorem shorter_witness {Y : TNEPath} {f : Grading Y} {i t : Edge Y}
    (j : Edge Y) (h : FirstHShadow f i t) (hlt : cyclicLength i t < cyclicLength i j) :
    HWitness f i j t :=
  ⟨(by_length i j t).mpr hlt.le,h.2.1.1,fun e => (ne_of_lt hlt) (congrArg (cyclicLength i) e),h.2.1.2⟩

/-- Lemma 2.27, Claims 2(a) and 2(b). The greatest assignment witnesses the pair in both paths. -/
theorem reversed_node_witness
    (p : Vertical (NEReal P u v) → Horizontal (NEReal P u v))
    (hp : IsHPrecursor (NERealGrading g u v) p)
    (x : Horizontal (NEReal P u v)) (w : Vertical (NEReal P u v))
    (hn : IsNode (NERealGrading g u v) p x w)
    (j : Edge (NEReal P u v)) (hj : j.val < edgeIndex x.val) :
    let i := (edgeEquiv _).symm x.val
    let t := (edgeEquiv _).symm w.val
    IsGreatest {k | ∃ y, p y = x ∧ edgeIndex y.val = k} t.val ∧
    HWitness (NERealGrading g u v) i j t ∧
    HWitness g (ambientAt u v i) (ambientAt u v j) (ambientAt u v t) := by
  let i := (edgeEquiv _).symm x.val
  let t := (edgeEquiv _).symm w.val
  have h := node_last_assignment _ p hp x w hn
  have hji : j.val < i.val := hj
  have hit : i.val < t.val := h.2.2
  have hne : i ≠ j := fun he => (ne_of_lt hji) (congrArg Fin.val he.symm)
  have ha := ambient_node_endpoint g u v p hp x w hn
  simp only [cyclicAmbientEdge,Equiv.symm_apply_apply] at ha
  refine ⟨h.1, shorter_witness j (node_first_shadow _ p hp x w hn) ?_,
    shorter_witness (ambientAt u v j) (show FirstHShadow g (ambientAt u v i) (ambientAt u v t) from ha) ?_⟩
  · change cyclicLength i t < cyclicLength i j
    have ht := t.isLt
    unfold cyclicLength
    split_ifs <;> omega
  · change cyclicLength (ambientAt u v i) (ambientAt u v t) <
      cyclicLength (ambientAt u v i) (ambientAt u v j)
    have hc := complements (ambientAt u v i) (ambientAt u v j) ((distinctAt u v).ne hne)
    rw [mapped_length u v j i hji.le] at hc
    rw [mapped_length u v i t hit.le]
    have ht : t.val < P.steps.length := lt_of_lt_of_le (cyclicRealizationIndex u v t).isLt
      (cyclicLength_le u v)
    have bound (a b c d n : ℕ) (h₁ : b < a) (h₂ : a < c) (h₃ : c < n)
        (h₄ : d + (a+1-b) = n+2) : c+1-a < d := by omega
    exact bound i.val j.val t.val _ P.steps.length hji hit ht hc

def HasPositiveNodes {Y : TNEPath} (f : Grading Y)
    (p : Vertical Y → Horizontal Y) : Prop :=
  ∀ x : Horizontal Y, 0 < f x.val → ∃ w, IsNode f p x w

private theorem mapped_grade (i : Edge (NEReal P u v)) :
    NERealGrading g u v (edgeEquiv _ i) = g (edgeEquiv P (ambientAt u v i)) :=
  congrArg g (at_edge u v i)

private theorem reversed_pair (p : Vertical (NEReal P u v) → Horizontal (NEReal P u v))
    (hp : IsHPrecursor (NERealGrading g u v) p)
    (hn : HasPositiveNodes (NERealGrading g u v) p)
    (i j : Edge (NEReal P u v)) (hi : (NEReal P u v).steps.get i = true)
    (hpos : 0 < NERealGrading g u v (edgeEquiv _ i)) (hji : j.val < i.val) :
    ∃ t, HWitness (NERealGrading g u v) i j t ∧
      HWitness g (ambientAt u v i) (ambientAt u v j) (ambientAt u v t) := by
  let x : Horizontal (NEReal P u v) := ⟨edgeEquiv _ i, by simpa using hi⟩
  obtain ⟨w,hw⟩ := hn x hpos
  have hh := reversed_node_witness g u v p hp x w hw j
    (by simpa only [x,edgeIndex,Equiv.symm_apply_apply] using hji)
  exact ⟨(edgeEquiv _).symm w.val,by simpa only [x,Equiv.symm_apply_apply] using hh.2⟩

private theorem witness_mem {Y : TNEPath} {f : Grading Y} {i j t : Edge Y}
    (h : HWitness f i j t ∨ VWitness f i j t) : edgeEquiv _ t ∈ cyclicNE _ i j :=
  h.elim (fun h => h.1) (fun h => h.1)

/-- Lemma 2.27, Claim 3(a). Restrict a compatible grading to the realized interval. -/
theorem compatible_restriction (p : Vertical (NEReal P u v) → Horizontal (NEReal P u v))
    (hp : IsHPrecursor (NERealGrading g u v) p)
    (hn : HasPositiveNodes (NERealGrading g u v) p) (hc : Compatible g) :
    Compatible (NERealGrading g u v) := by
  intro i j hi hj hgi hgj
  rcases le_or_gt i.val j.val with hij | hji
  · rw [mapped_grade] at hgi hgj
    obtain ⟨t,ht⟩ := hc (ambientAt u v i) (ambientAt u v j)
      ((ambient_direction u v i).symm.trans hi) ((ambient_direction u v j).symm.trans hj) hgi hgj
    have hm := witness_mem ht
    rw [← (ordered_interval g u v i j hij).1] at hm
    obtain ⟨e,he,het⟩ := Finset.mem_image.mp hm
    obtain ⟨k,rfl⟩ := (edgeEquiv _).surjective e
    rw [at_edge] at het
    have hkt := (edgeEquiv P).injective het
    subst t
    obtain ⟨hl,hu⟩ := (linear_mem i j k hij).mp he
    exact ⟨k,(ordered_witnesses g u v i k j hl hu).mp ht⟩
  · obtain ⟨t,ht,_⟩ := reversed_pair g u v p hp hn i j hi hgi hji
    exact ⟨t,.inl ht⟩

private theorem positive_inside (a : Edge P) (ha : 0 < zeroExtension g u v (edgeEquiv P a)) :
    ∃ i, ambientAt u v i = a ∧ 0 < NERealGrading g u v (edgeEquiv _ i) := by
  have hm : edgeEquiv P a ∈ cyclicNE P u v := by
    by_contra he
    rw [zeroExtension_off g u v _ he] at ha
    omega
  rw [zeroExtension_on g u v _ hm] at ha
  obtain ⟨k,hk⟩ := (mem_cyclicNE _ _ _).mp hm
  obtain ⟨i,rfl⟩ := (cyclicRealizationIndex u v).surjective k
  have h : ambientAt u v i = a := (edgeEquiv P).injective hk
  exact ⟨i,h,by rw [mapped_grade,h]; exact ha⟩

/-- Lemma 2.27, Claim 3(b). No first-shadow hypothesis on the interval is needed. -/
theorem compatible_zero_extension (p : Vertical (NEReal P u v) → Horizontal (NEReal P u v))
    (hp : IsHPrecursor (NERealGrading g u v) p)
    (hn : HasPositiveNodes (NERealGrading g u v) p) :
    Compatible (zeroExtension g u v) ↔ Compatible (NERealGrading g u v) := by
  let G := zeroExtension g u v
  have he : NERealGrading G u v = NERealGrading g u v := NEReal_zeroExtension g u v
  have hp' : IsHPrecursor (NERealGrading G u v) p := he.symm ▸ hp
  have hn' : HasPositiveNodes (NERealGrading G u v) p := he.symm ▸ hn
  constructor
  · intro hc
    rw [←he]
    exact compatible_restriction G u v p hp' hn' hc
  intro hc a b ha hb hga hgb
  obtain ⟨i,rfl,hgi⟩ := positive_inside g u v a hga
  obtain ⟨j,rfl,hgj⟩ := positive_inside g u v b hgb
  have hi := (ambient_direction u v i).trans ha
  rcases le_or_gt i.val j.val with hij | hji
  · obtain ⟨t,ht⟩ := hc i j hi ((ambient_direction u v j).trans hb) hgi hgj
    obtain ⟨hl,hu⟩ := (linear_mem i j t hij).mp (witness_mem ht)
    refine ⟨ambientAt u v t,(ordered_witnesses G u v i t j hl hu).mpr ?_⟩
    rw [he]
    exact ht
  · obtain ⟨t,_,ht⟩ := reversed_pair G u v p hp' hn' i j hi (by rw [he]; exact hgi) hji
    exact ⟨ambientAt u v t,.inl ht⟩

/-- Lemma 2.28, Claims 1(a)–1(c). One geometric h-precursor gives nodes at all positive
horizontal edges and identifies their endpoints in the ambient path. -/
theorem shadow_geometric_nodes (hg : 0 < g (edgeEquiv P u)) (hs : FirstHShadow g u v) :
    let f := NERealGrading g u v
    ∃ p, IsHPrecursor f p ∧ HasPositiveNodes f p ∧
      ∀ x : Horizontal (NEReal P u v), 0 < f x.val → ∃ w, IsNode f p x w ∧
        FirstHShadow g ((edgeEquiv P).symm (cyclicAmbientEdge u v x.val))
          ((edgeEquiv P).symm (cyclicAmbientEdge u v w.val)) := by
  let X := NEReal P u v
  let f := NERealGrading g u v
  have hh : ∃ q, KroneckerPredecessor.ValidThrough (occurrenceWord f) q X.steps.length ∧
      KroneckerPaperConnected.FullRoot (occurrenceWord f) q := by
    have he : occurrenceWord f = KroneckerPaperTraceBridge.sample (geometricTrace f)
        X.steps.length := KroneckerBalanceTraceCorrespondence.geometricWord_eq f
    rw [he]
    suffices ∀ n, n = cyclicLength u v →
        ∃ q, KroneckerPredecessor.ValidThrough (KroneckerPaperTraceBridge.sample (geometricTrace f) n) q n ∧
          KroneckerPaperConnected.FullRoot (KroneckerPaperTraceBridge.sample (geometricTrace f) n) q from
      this X.steps.length (cyclicRealization_length u v)
    rintro _ rfl
    obtain ⟨q,hq,hr,_⟩ := NEReal_shadow_nodes g u v hg hs
    exact ⟨q,hq,hr⟩
  obtain ⟨q,hq,hr⟩ := hh
  obtain ⟨p,hp⟩ := (hPrecursor_exists_iff f).mpr
    (KroneckerPredecessor.valid_implies_prefix_inequalities _ q hq)
  have ht : KroneckerPaperConnected.FullRoot (occurrenceWord f) (ownerIndex f p) := by
    have he : occurrenceWord f = KroneckerPaperTraceBridge.sample (geometricTrace f)
        X.steps.length := KroneckerBalanceTraceCorrespondence.geometricWord_eq f
    have hv := owner_valid f p hp
    rw [he] at hq hr hv ⊢
    exact KroneckerPredecessor.root_component_full_node
      (KroneckerPaperConnected.fullRoot_rootComponent hq hr) hv
  obtain ⟨a,b,hab,ha,hb⟩ := ht
  obtain ⟨x,hx⟩ := (KroneckerPaperPathGradings.horizontalEquiv (bounded f)).surjective
    ⟨a,hab.start_horizontal⟩
  obtain ⟨w,hw⟩ := (KroneckerPaperPathGradings.verticalEquiv (bounded f)).surjective
    ⟨b,hab.end_vertical⟩
  have hx' : (edgeEquiv X).symm x.val = a := congrArg Subtype.val hx
  have hw' : (edgeEquiv X).symm w.val = b := congrArg Subtype.val hw
  have hn : IsNode f p x w := (node_indices f p x w).mpr (by rw [hx',hw']; exact hab)
  have allNodes : HasPositiveNodes f p := by
    intro y hy
    by_cases h : y = x
    · subst y
      exact ⟨w,hn⟩
    have hne : ((edgeEquiv X).symm y.val).val ≠ ((edgeEquiv X).symm x.val).val :=
      fun e => h (Subtype.ext ((edgeEquiv X).symm.injective (Fin.ext e)))
    have hlt : edgeIndex x.val < edgeIndex y.val := by
      unfold edgeIndex
      rw [hx',ha] at hne ⊢
      exact Nat.pos_of_ne_zero hne
    have hle : edgeIndex y.val ≤ edgeIndex w.val := by
      unfold edgeIndex
      rw [hw']
      exact Nat.le_of_lt_succ (show ((edgeEquiv X).symm y.val).val < b.val + 1 by
        rw [hb]
        exact ((edgeEquiv X).symm y.val).isLt)
    obtain ⟨z,hz,_⟩ := node_inside f p hp x y w hn hlt hle hy
    exact ⟨z,hz⟩
  refine ⟨p,hp,allNodes,?_⟩
  intro y hy
  obtain ⟨z,hz⟩ := allNodes y hy
  exact ⟨z,hz,ambient_node_endpoint g u v p hp y z hz⟩

end KroneckerNaturalPathGradings
