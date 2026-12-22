import KingWalterPunctured
import KingWalterThin

/-! Affine charts and the Euler characteristic of a complex scalar quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace KingWalterExperiment


variable {m : ℕ} {X : Type} [TopologicalSpace X] {q : Punctured m → X}


def chart (q : Punctured m → X) (i : Fin m) : Set X :=
  {x | ∃ z, q z = x ∧ z.val i ≠ 0}

omit [TopologicalSpace X] in
theorem mem_chart (hf : scalarFibers q) (i : Fin m) (z : Punctured m) :
    q z ∈ chart q i ↔ z.val i ≠ 0 := by
  constructor
  · rintro ⟨w, hw, hi⟩
    obtain ⟨c, hc, he⟩ := (hf w z).mp hw
    rw [he i]
    exact mul_ne_zero hc hi
  · exact fun h => ⟨z, rfl, h⟩

theorem chart_open (hq : Topology.IsQuotientMap q) (hf : scalarFibers q) (i : Fin m) :
    IsOpen (chart q i) := by
  apply hq.isCoinducing.isOpen_preimage.mp
  rw [show q ⁻¹' chart q i = {z : Punctured m | z.val i ≠ 0} from Set.ext (mem_chart hf i)]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtypeVal) continuous_const

def ofSlice (i : Fin m) (z : affineSlice i) : Punctured m :=
  ⟨z.val, fun h => one_ne_zero ((show z.val i = 1 from z.property).symm.trans (congrFun h i))⟩

omit [TopologicalSpace X] in
theorem ofSlice_mem (q : Punctured m → X) (i : Fin m) (z : affineSlice i) :
    q (ofSlice i z) ∈ chart q i :=
  ⟨ofSlice i z, rfl, ne_of_eq_of_ne (show z.val i = 1 from z.property) one_ne_zero⟩

def sectionPoint (hq : Topology.IsQuotientMap q) (x : X) : Punctured m :=
  Classical.choose (hq.surjective x)

theorem sectionPoint_eq (hq : Topology.IsQuotientMap q) (x : X) :
    q (sectionPoint hq x) = x := Classical.choose_spec (hq.surjective x)

theorem sectionPoint_ne (hq : Topology.IsQuotientMap q) (hf : scalarFibers q) (i : Fin m)
    (x : chart q i) : (sectionPoint hq x.val).val i ≠ 0 := by
  rw [← mem_chart hf, sectionPoint_eq hq x.val]
  exact x.property

def chartCoords (hq : Topology.IsQuotientMap q) (hf : scalarFibers q)
    (i : Fin m) (x : chart q i) : affineSlice i :=
  ⟨fun j => (sectionPoint hq x.val).val j / (sectionPoint hq x.val).val i,
    div_self (sectionPoint_ne hq hf i x)⟩

theorem chartCoords_formula (hq : Topology.IsQuotientMap q) (hf : scalarFibers q)
    (i : Fin m) (z : Punctured m) (hz : q z ∈ chart q i) (j : Fin m) :
    (chartCoords hq hf i ⟨q z, hz⟩).val j = z.val j / z.val i := by
  obtain ⟨c, hc, he⟩ := (hf z (sectionPoint hq (q z))).mp (sectionPoint_eq hq _).symm
  change (sectionPoint hq (q z)).val j / (sectionPoint hq (q z)).val i = _
  rw [he j, he i, mul_div_mul_left _ _ hc]

/-- The chosen representatives need no continuity. The quotient map tests continuity
of the normalized coordinates after pullback to the open cone. -/
theorem continuous_chartCoords (hq : Topology.IsQuotientMap q) (hf : scalarFibers q)
    (i : Fin m) : Continuous (chartCoords hq hf i) := by
  apply (hq.restrictPreimage_isOpen (chart_open hq hf i)).continuous_iff.mpr
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have h (k : Fin m) : Continuous (fun z : q ⁻¹' chart q i => z.val.val k) :=
    (continuous_apply k).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hn (z : q ⁻¹' chart q i) : z.val.val i ≠ 0 := (mem_chart hf i z.val).mp z.property
  exact ((h j).div (h i) hn).congr fun z => (chartCoords_formula hq hf i z.val z.property j).symm

def affineChart (hq : Topology.IsQuotientMap q) (hf : scalarFibers q)
    (i : Fin m) : affineSlice i ≃ₜ chart q i where
  toFun z := ⟨q (ofSlice i z), ofSlice_mem q i z⟩
  invFun := chartCoords hq hf i
  left_inv := by
    intro z
    apply Subtype.ext
    funext j
    rw [chartCoords_formula hq hf i (ofSlice i z)]
    change z.val j / z.val i = z.val j
    rw [show z.val i = 1 from z.property, div_one]
  right_inv := by
    intro x
    apply Subtype.ext
    change q (ofSlice i (chartCoords hq hf i x)) = x.val
    refine Eq.trans ?_ (sectionPoint_eq hq x.val)
    apply (hf _ _).mpr
    refine ⟨(sectionPoint hq x.val).val i, sectionPoint_ne hq hf i x, fun j => ?_⟩
    exact (mul_div_cancel₀ _ (sectionPoint_ne hq hf i x)).symm
  continuous_toFun := (hq.continuous.comp (show Continuous (ofSlice i) from
    continuous_subtypeVal.subtype_mk _)).subtype_mk _
  continuous_invFun := continuous_chartCoords hq hf i

def restrictIntersection {Y : Type} [TopologicalSpace Y] {A B : Set X} {C D : Set Y}
    (e : A ≃ₜ C) (h : ∀ x : A, x.val ∈ B ↔ (e x).val ∈ D) :
    (A ∩ B : Set X) ≃ₜ (C ∩ D : Set Y) := by
  let f : (A ∩ B : Set X) → A := fun x => ⟨x.val, x.property.1⟩
  let g : (C ∩ D : Set Y) → C := fun x => ⟨x.val, x.property.1⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  have hg : Continuous g := continuous_subtypeVal.subtype_mk _
  refine
    { toFun := fun x => ⟨(e (f x)).val, (e (f x)).property, (h _).mp x.property.2⟩
      invFun := fun y => ⟨(e.symm (g y)).val, (e.symm (g y)).property, (h _).mpr ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (continuous_subtypeVal.comp (e.continuous.comp hf)).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp (e.symm.continuous.comp hg)).subtype_mk _ }
  · rw [e.apply_symm_apply]
    exact y.property.2
  · intro x
    exact Subtype.ext (congrArg (fun z : A => z.val) (e.symm_apply_apply (f x)))
  · intro y
    exact Subtype.ext (congrArg (fun z : C => z.val) (e.apply_symm_apply (g y)))

def chartUnion (q : Punctured m → X) (s : Finset (Fin m)) : Set X :=
  {x | ∃ i ∈ s, x ∈ chart q i}

theorem chartUnion_open (hq : Topology.IsQuotientMap q) (hf : scalarFibers q)
    (s : Finset (Fin m)) : IsOpen (chartUnion q s) := by
  rw [show chartUnion q s = ⋃ i ∈ s, chart q i by ext; simp [chartUnion]]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => chart_open hq hf i

theorem chartUnion_euler (hq : Topology.IsQuotientMap q) (hf : scalarFibers q)
    (s : Finset (Fin m)) : HasEuler (chartUnion q s) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show chartUnion q ∅ = ∅ by ext; simp [chartUnion], Finset.card_empty, Nat.cast_zero]
    exact empty_euler _
  | @insert i s hi ih =>
    have he : chartUnion q (insert i s) = chart q i ∪ chartUnion q s := by
      ext x
      simp [chartUnion]
    have hb (z : affineSlice i) :
        z.val ∈ previous s ↔ (affineChart hq hf i z).val ∈ chartUnion q s := by
      change (∃ j ∈ s, z.val j ≠ 0) ↔ ∃ j ∈ s, q (ofSlice i z) ∈ chart q j
      simp only [mem_chart hf]
      rfl
    have h0 := transfer_euler (restrictIntersection (affineChart hq hf i) hb).symm
      (overlap_euler i s hi)
    have h1 := transfer_euler (affineChart hq hf i).symm (affineSlice_euler i)
    rw [he, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm]
    simpa only [sub_zero] using union_euler (chart_open hq hf i)
      (chartUnion_open hq hf s) h1 ih h0

theorem scalarQuotient_euler (hq : Topology.IsQuotientMap q) (hf : scalarFibers q) :
    HasEuler X m := by
  have hu : chartUnion q Finset.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z, rfl⟩ := hq.surjective x
    have h : ∃ i, z.val i ≠ 0 := by
      by_contra! h
      exact z.property (funext h)
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_univ i, (mem_chart hf i z).mpr hi⟩
  have he := chartUnion_euler hq hf Finset.univ
  rw [hu, Finset.card_univ, Fintype.card_fin] at he
  exact transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph X).symm he

open KroneckerScopedModuli KroneckerAllMPublishedDatum

/-- An exact calculation in the production definition, including the empty case m = 0. -/
theorem euler_one_one (G : Geometry) (m : ℕ) : G.euler (datum m 1 1) = m := by
  obtain ⟨_, he⟩ := scalarQuotient_euler (thinProject_quotient G m) (thinProject_fibers G m)
  exact he

theorem positive_one_one (G : Geometry) (m : ℕ) (h : Nonempty (G.space (datum m 1 1))) :
    1 ≤ G.euler (datum m 1 1) := by
  obtain ⟨x⟩ := h
  obtain ⟨z, _⟩ := (thinProject_quotient G m).surjective x
  have hm : m ≠ 0 := by
    intro h0
    subst m
    exact z.property (funext fun i => Fin.elim0 i)
  rw [euler_one_one]
  omega

end KingWalterExperiment
