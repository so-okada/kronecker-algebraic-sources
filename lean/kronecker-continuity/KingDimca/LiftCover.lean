import SignCover
import CompactCollar
import CommonCutoff
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected

/-! Section 2.1. Lift sign covers and construct product coordinates at infinity.
The proof uses TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected.
Compare Dimca, Chapter 1, (6.9)–(6.10) for the topological reduction. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti MvPolynomial

variable {n : ℕ} {α : Type} {H : Set (Fin n → ℝ)} {label : (Fin n → ℝ) → ℝ → α}

/-- One finite family records the active strata, the closed charts and
the complete collision pattern needed to interpolate the marks. -/
def baseTests (K : SignCover H label) :
    (Σ i : K.idx, Option (Option (Fin (K.count i) × Fin (K.count i)))) →
      Set (Fin n → ℝ)
  | ⟨i, none⟩ => K.A i
  | ⟨i, some none⟩ => K.D i
  | ⟨i, some (some (l, m))⟩ => Subtype.val '' {x : K.D i | K.root i l x = K.root i m x}

theorem baseTests_semi (K : SignCover H label) : ∀ j, IsSemialgebraic (baseTests K j) := by
  rintro ⟨i, j⟩
  cases j with
  | none => exact K.sa i
  | some j =>
    cases j with
    | none => exact K.sd i
    | some p => exact K.collision i p.1 p.2

/-- Lift all labels simultaneously. The base product may have been
constructed on a smaller region, as occurs when increasing a cutoff. -/
theorem lift_sign_cover (K : SignCover H label) {Y : Set (Fin n → ℝ)} (hy : Y ⊆ H)
    {F T : Type} [TopologicalSpace F] [TopologicalSpace T] (e : Y ≃ₜ F × T) (t₀ : T)
    (same : ∀ x y : Y, (e x).1 = (e y).1 → ∀ j, x.val ∈ baseTests K j ↔ y.val ∈ baseTests K j) :
    ∃ w : Y × ℝ ≃ₜ (F × ℝ) × T, (∀ z, (w z).2 = (e z.1).2) ∧
      ∀ z z', (w z).1 = (w z').1 → label z.1.val z.2 = label z'.1.val z'.2 := by
  classical
  let : Finite K.idx := K.fin
  let r := fun x : Y => e.symm ((e x).1, t₀)
  have cr : Continuous r := by unfold r; fun_prop
  have inv (x : Y) := same x (r x) (by unfold r; rw [e.apply_symm_apply])
  let D := fun i => (Subtype.val : Y → Fin n → ℝ) ⁻¹' K.D i
  have hd (i) : IsClosed (D i) := (K.closed i).preimage continuous_subtypeVal
  have cover (x : Y) : ∃ i, x ∈ D i := by
    obtain ⟨i, hi⟩ := K.active x.val (hy x.property)
    exact ⟨i, K.sub i hi⟩
  let a := fun i (x : D i) => (⟨x.val.val, x.property⟩ : K.D i)
  let b := fun i (x : D i) => (⟨(r x.val).val,
    (inv x.val ⟨i, some none⟩).mp x.property⟩ : K.D i)
  have ca (i) : Continuous (a i) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have cb (i) : Continuous (b i) :=
    (continuous_subtypeVal.comp (cr.comp continuous_subtypeVal)).subtype_mk _
  have coll (i) (x : D i) (l m : Fin (K.count i)) :
      K.root i l (a i x) = K.root i m (a i x) ↔ K.root i l (b i x) = K.root i m (b i x) := by
    have test (y : K.D i) : y.val ∈ baseTests K ⟨i, some (some (l, m))⟩ ↔
        K.root i l y = K.root i m y := by
      constructor
      · rintro ⟨z, hz, h⟩
        exact (Subtype.ext h : z = y) ▸ (show K.root i l z = K.root i m z from hz)
      · exact fun h => ⟨y, h, rfl⟩
    exact (test (a i x)).symm.trans ((inv x.val _).trans (test (b i x)))
  obtain ⟨f, cf, cg, hf, _⟩ := closed_stack_transport D hd cover K.count
    (fun i l x => K.root i l (a i x)) (fun i l x => K.root i l (b i x))
    (fun i l => (K.cont i l).comp (ca i)) (fun i l => (K.cont i l).comp (cb i))
    (fun i x => K.mono i (a i x)) (fun i x => K.mono i (b i x)) coll
    (fun i j x hi hj => K.agree i j x.val hi hj)
    (fun i j x hi hj => K.agree i j (r x).val (b i ⟨x, hi⟩).property (b j ⟨x, hj⟩).property)
  have he (x : Y) (t : ℝ) : label x.val t = label (r x).val (f x t) := by
    obtain ⟨i, hi⟩ := K.active x.val (hy x.property)
    let y : D i := ⟨x, K.sub i hi⟩
    exact K.carry i (a i y) (b i y) hi ((inv x ⟨i, none⟩).mp hi) (f x) (hf i y) t
  refine ⟨lift_stack_coordinates e f cf cg, fun _ => rfl, ?_⟩
  rintro ⟨x, t⟩ ⟨y, s⟩ h
  change ((e x).1, f x t) = ((e y).1, f y s) at h
  exact (he x t).trans ((congrArg (fun z : F × ℝ => label (e.symm (z.1, t₀)).val z.2) h).trans
    (he y s).symm)

/-- The full ambient product keeps all members of any finite family
constant along the parameter, beyond an arbitrarily prescribed bound. -/
def SimultaneousRay (n : ℕ) : Prop :=
  ∀ (ι : Type) [Finite ι] (S : ι → Set (Fin (n + 1) → ℝ)),
    (∀ i, IsSemialgebraic (S i)) → ∀ a : ℝ, ∃ b ≥ a,
      ∃ F : Type, ∃ _ : TopologicalSpace F, ∃ e : upperRegion n b ≃ₜ F × Ici b,
        (∀ x, (e x).2.val = x.val (Fin.last n)) ∧
        ∀ x y, (e x).1 = (e y).1 → ∀ i, x.val ∈ S i ↔ y.val ∈ S i

/-- Combine independently chosen sign presentations without changing
the interpretation of any member of the finite family. -/
theorem common_sign_tests {σ ι : Type} [Finite ι] (S : ι → Set (σ → ℝ))
    (hs : ∀ i, IsSemialgebraic (S i)) :
    ∃ m : ℕ, ∃ P : Fin m → MvPolynomial σ ℝ, ∀ x y : σ → ℝ,
      (∀ i, SignType.sign (eval x (P i)) = SignType.sign (eval y (P i))) →
      ∀ j, x ∈ S j ↔ y ∈ S j := by
  classical
  choose k p Φ he using fun i => (hs i).exists_eq_setOf_sign_eval
  let J := Σ i, Fin (k i)
  let : Fintype J := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let Q : J → MvPolynomial σ ℝ := fun j => p j.1 j.2
  refine ⟨Fintype.card J, Q ∘ e.symm, fun x y h j => ?_⟩
  have hv : (fun l => SignType.sign (eval x (p j l))) =
      fun l => SignType.sign (eval y (p j l)) := by
    funext l
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h (e ⟨j, l⟩)
  rw [he j]
  exact (congrArg (Φ j) hv).to_iff

theorem one_coordinate_cutoff {S : Set (Fin 1 → ℝ)} (hs : IsSemialgebraic S) :
    ∃ b : ℝ, ∀ x y : Fin 1 → ℝ, b ≤ x 0 → b ≤ y 0 → x ∈ S → y ∈ S := by
  classical
  obtain ⟨E, hf, _, hc, he⟩ := hs.exists_finite_isConnected_partition
  let : Finite E := hf.to_subtype
  let p := fun x : Fin 1 → ℝ => x 0
  choose r hr using fun i : E => connected_range_cutoff
    ((hc i.val i.property).1.image p (continuous_apply _).continuousOn)
  obtain ⟨b, hb⟩ := (finite_range r).bddAbove
  refine ⟨b, fun x y hx hy h => ?_⟩
  rw [← he] at h ⊢
  obtain ⟨C, hC, hxc⟩ := mem_sUnion.mp h
  let i : E := ⟨C, hC⟩
  have hi : r i ≤ b := hb (mem_range_self i)
  obtain ⟨z, hz, eq⟩ := hr i (p x) (hi.trans hx) ⟨x, hxc, rfl⟩
    (show p y ∈ Ici (r i) from hi.trans hy)
  have hzy : z = y := by
    funext l
    rw [Subsingleton.elim l (0 : Fin 1)]
    exact eq
  exact mem_sUnion_of_mem (hzy ▸ (show z ∈ C from hz)) hC

theorem simultaneous_ray_zero : SimultaneousRay 0 := by
  classical
  intro ι inst S hs a
  choose r hr using fun i => one_coordinate_cutoff (hs i)
  obtain ⟨c, hc⟩ := (finite_range r).bddAbove
  let b := max a c
  let e : upperRegion 0 b ≃ₜ Unit × Ici b :=
    { toFun := fun x => ((), ⟨x.val 0, x.property⟩)
      invFun := fun z => ⟨fun _ => z.2.val, z.2.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        have hi : i = 0 := by omega
        rw [hi]
      right_inv := fun z => Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := continuous_const.prodMk
        (((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _)
      continuous_invFun := by fun_prop }
  refine ⟨b, le_max_left _ _, Unit, inferInstance, e, fun _ => rfl, fun x y _ i => ?_⟩
  have h : r i ≤ b := (hc (mem_range_self i)).trans (le_max_right _ _)
  exact ⟨hr i _ _ (h.trans x.property) (h.trans y.property),
    hr i _ _ (h.trans y.property) (h.trans x.property)⟩

variable {m : ℕ}

/-- Unpack the last coordinate, with the ray bound in its subtype. -/
def unpackRay (n : ℕ) (b : ℝ) : upperRegion n b ≃ₜ (Fin n → ℝ) × Ici b where
  toFun x := (fun i => x.val i.castSucc, ⟨x.val (Fin.last n), x.property⟩)
  invFun z := ⟨Fin.snoc z.1 z.2.val, by
    change b ≤ (Fin.snoc z.1 z.2.val : Fin (n + 1) → ℝ) (Fin.last n)
    rw [Fin.snoc_last]
    exact z.2.property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    cases i using Fin.lastCases <;> simp
  right_inv := by
    intro z
    apply Prod.ext
    · funext i
      simp
    · apply Subtype.ext
      simp
  continuous_toFun := (continuous_pi fun i =>
    (continuous_apply i.castSucc).comp continuous_subtypeVal).prodMk
    (((continuous_apply (Fin.last n)).comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.lastCases <;> simp only [Fin.snoc_castSucc, Fin.snoc_last] <;> fun_prop

/-- The same spatial chart on a smaller closed ray. -/
def rayChart (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) (b : ℝ) :
    upperRegion n b × ℝ ≃ₜ upperRegion (n + 1) b :=
  let e := spatialChart v hv
  let h : (ℝ × (Fin n → ℝ)) ≃ₜ (Fin (n + 1) → ℝ) :=
    { toFun := fun x => (e (x, 0)).1
      invFun := fun x => (e.symm (x, 0)).1
      left_inv := fun x => congrArg Prod.fst (e.symm_apply_apply (x, 0))
      right_inv := fun x => congrArg Prod.fst (e.apply_symm_apply (x, 0))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  ((unpackRay n b).prodCongr (Homeomorph.refl ℝ)).trans
    ((Homeomorph.prodComm _ _).trans
      ((Homeomorph.prodAssoc _ _ _).symm.trans
        ((h.prodCongr (Homeomorph.refl (↥(Ici b)))).trans (unpackRay (n + 1) b).symm)))

theorem rayChart_height (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) (b : ℝ)
    (z : upperRegion n b × ℝ) :
    (rayChart v hv b z).val (Fin.last (n + 1)) = z.1.val (Fin.last n) := by
  change (Fin.snoc (spatialChart v hv ((z.2, fun i : Fin n => z.1.val i.castSucc), 0)).1
    (z.1.val (Fin.last n)) : Fin (n + 1 + 1) → ℝ) (Fin.last (n + 1)) = _
  rw [Fin.snoc_last]

/-- Reading a transformed sign at a chart point agrees with reading
the original sign after the ambient change of coordinates. -/
theorem rayChart_sign (P : Fin m → MvPolynomial (Fin (n + 1 + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) (b : ℝ)
    (z : upperRegion n b × ℝ) (i : Fin m) :
    signLabel (fun j => chartPolynomial v (withParameter (P j))) z.1.val z.2 i =
      SignType.sign (eval (rayChart v hv b z).val (P i)) :=
  congrArg SignType.sign (chartPolynomial_eval v hv (P i) z.1.val z.2)

/-- The smaller-dimensional product preserves strata, closed charts and
collisions together. Its larger cutoff is harmless for interpolation. -/
theorem simultaneous_ray_succ (ih : SimultaneousRay n) : SimultaneousRay (n + 1) := by
  classical
  intro ι inst S hs a
  obtain ⟨m, P, test⟩ := common_sign_tests S hs
  obtain ⟨v, c, hv, ⟨K⟩⟩ := spatial_sign_cover P
  let : Finite K.idx := K.fin
  obtain ⟨b, hb, F, tF, e, height, same⟩ := ih _ (baseTests K) (baseTests_semi K) (max a c)
  have ha : a ≤ b := (le_max_left _ _).trans hb
  have hc : c ≤ b := (le_max_right _ _).trans hb
  have sub : upperRegion n b ⊆ upperRegion n c := fun _ h => hc.trans h
  obtain ⟨w, hw, lab⟩ := lift_sign_cover K sub e ⟨b, Set.mem_Ici.mpr le_rfl⟩ same
  let j := rayChart v hv b
  refine ⟨b, ha, F × ℝ, inferInstance, j.symm.trans w, ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := j.surjective x
    change (w (j.symm (j z))).2.val = (j z).val _
    rw [j.symm_apply_apply, hw, height]
    exact (rayChart_height v hv b z).symm
  · intro x y h
    obtain ⟨z, rfl⟩ := j.surjective x
    obtain ⟨z', rfl⟩ := j.surjective y
    change (w (j.symm (j z))).1 = (w (j.symm (j z'))).1 at h
    rw [j.symm_apply_apply, j.symm_apply_apply] at h
    refine test _ _ fun i => ?_
    exact (rayChart_sign P v hv b z i).symm.trans
      ((congrFun (lab z z' h) i).trans (rayChart_sign P v hv b z' i))

theorem simultaneous_ray (n : ℕ) : SimultaneousRay n := by
  induction n with
  | zero => exact simultaneous_ray_zero
  | succ _ ih => exact simultaneous_ray_succ ih

/-- Restrict the ambient product to any semialgebraic input. -/
theorem semialgebraic_ray {S : Set (Fin (n + 1) → ℝ)} (hs : IsSemialgebraic S)
    (a : ℝ) : ∃ b ≥ a, ∃ F : Type, ∃ _ : TopologicalSpace F,
      ∃ e : {x : upperRegion n b // x.val ∈ S} ≃ₜ F × Ici b,
        ∀ x, (e x).2.val = x.val.val (Fin.last n) := by
  obtain ⟨b, hb, F, tF, e, ht, same⟩ := simultaneous_ray n Unit (fun _ => S) (fun _ => hs) a
  let A := {z : F | (e.symm (z, ⟨b, Set.mem_Ici.mpr le_rfl⟩)).val ∈ S}
  have h (x : upperRegion n b) : x.val ∈ S ↔ (e x).1 ∈ A :=
    same x (e.symm ((e x).1, ⟨b, Set.mem_Ici.mpr le_rfl⟩)) (by rw [e.apply_symm_apply]) ()
  obtain ⟨u, hu⟩ := restrict_product_coordinates e {x | x.val ∈ S} A h
  exact ⟨b, hb, A, inferInstance, u, fun x => (congrArg Subtype.val (hu x)).trans (ht x.val)⟩

/-- The coordinate norm is unchanged by enumeration. -/
theorem norm_enum {J : Type} [Fintype J] (e : J ≃ Fin n) (x : J → ℝ) :
    ‖x ∘ e.symm‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm x (e.symm i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      norm_le_pi_norm (x ∘ e.symm) (e i)

/-- Identify the norm end with the part of its graph above the cutoff.
The coordinates of the graph use an arbitrary enumeration of J. -/
def normEndGraph {J : Type} [Fintype J] (e : J ≃ Fin n) (Y : Set (J → ℝ)) (b : ℝ) :
    {x : Y // b ≤ ‖x.val‖} ≃ₜ
      {z : upperRegion n b // z.val ∈ normLift '' {y | y ∘ e ∈ Y}} := by
  let X := {x : Y | b ≤ ‖x.val‖}
  let Z := {z : upperRegion n b | z.val ∈ normLift '' {y | y ∘ e ∈ Y}}
  let f := fun x : X => normLift (x.val.val ∘ e.symm)
  have cf : Continuous f := continuous_normLift.comp (continuous_pi fun i =>
    (continuous_apply (e.symm i)).comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have hf (x : X) : f x ∈ upperRegion n b := by
    change b ≤ normLift (x.val.val ∘ e.symm) (Fin.last n)
    rw [normLift, Fin.snoc_last, norm_enum]
    exact x.property
  have hf' (x : X) : (⟨f x, hf x⟩ : upperRegion n b) ∈ Z := by
    refine ⟨x.val.val ∘ e.symm, ?_, rfl⟩
    change (x.val.val ∘ e.symm) ∘ e ∈ Y
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using x.val.property
  let g := fun z : Z => fun i : J => z.val.val (e i).castSucc
  have cg : Continuous g := continuous_pi fun i =>
    (continuous_apply (e i).castSucc).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hg (z : Z) : g z ∈ Y ∧ normLift (g z ∘ e.symm) = z.val.val := by
    obtain ⟨y, hy, he⟩ := z.property
    have eq : g z = y ∘ e := by
      funext i
      unfold g
      rw [← he]
      simp [normLift]
    rw [eq, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact ⟨hy, he⟩
  have hb (z : Z) : b ≤ ‖g z‖ := by
    have h : b ≤ z.val.val (Fin.last n) := z.val.property
    rw [← (hg z).2, normLift, Fin.snoc_last, norm_enum] at h
    exact h
  exact {
    toFun := fun x => ⟨⟨f x, hf x⟩, hf' x⟩
    invFun := fun z => ⟨⟨g z, (hg z).1⟩, hb z⟩
    left_inv := by
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change normLift (x.val.val ∘ e.symm) (e i).castSucc = x.val.val i
      simp [normLift]
    right_inv := fun z => Subtype.ext (Subtype.ext (hg z).2)
    continuous_toFun := (cf.subtype_mk hf).subtype_mk hf'
    continuous_invFun := (cg.subtype_mk _).subtype_mk _ }

/-- No closedness is needed for the product itself. -/
theorem norm_product_above {J : Type} [Fintype J] {Y : Set (J → ℝ)}
    (hs : IsSemialgebraic Y) (a : ℝ) :
    ∃ b ≥ a, ∃ F : Type, ∃ _ : TopologicalSpace F,
      ∃ e : {x : Y // b ≤ ‖x.val‖} ≃ₜ F × Ici b, ∀ x, (e x).2.val = ‖x.val.val‖ := by
  let e := Fintype.equivFin J
  obtain ⟨b, hb, F, tF, u, hu⟩ := semialgebraic_ray (normLift_semialgebraic (hs.preimage_comp e)) a
  let j := normEndGraph e Y b
  refine ⟨b, hb, F, tF, j.trans u, fun x => (hu (j x)).trans ?_⟩
  change normLift (x.val.val ∘ e.symm) (Fin.last _) = _
  rw [normLift, Fin.snoc_last, norm_enum]

theorem semialgebraic_product_ends : SemialgebraicProductEnds := by
  intro J inst Y _ hs
  obtain ⟨b, _, h⟩ := norm_product_above hs 0
  exact ⟨b, h⟩

theorem realization_of_compact_arcs (ha : CompactSemialgebraicArcs)
    (D : KroneckerPublishedModuli.Datum) :
    Nonempty (KroneckerScopedRealization.Realization D) :=
  realization_of_arcs_and_ends ha semialgebraic_product_ends D

end KingDimcaExperiment

#print axioms KingDimcaExperiment.baseTests
#print axioms KingDimcaExperiment.baseTests_semi
#print axioms KingDimcaExperiment.lift_sign_cover
#print axioms KingDimcaExperiment.SimultaneousRay
#print axioms KingDimcaExperiment.common_sign_tests
#print axioms KingDimcaExperiment.one_coordinate_cutoff
#print axioms KingDimcaExperiment.simultaneous_ray_zero
#print axioms KingDimcaExperiment.unpackRay
#print axioms KingDimcaExperiment.rayChart
#print axioms KingDimcaExperiment.rayChart_height
#print axioms KingDimcaExperiment.rayChart_sign
#print axioms KingDimcaExperiment.simultaneous_ray_succ
#print axioms KingDimcaExperiment.simultaneous_ray
#print axioms KingDimcaExperiment.semialgebraic_ray
#print axioms KingDimcaExperiment.norm_enum
#print axioms KingDimcaExperiment.normEndGraph
#print axioms KingDimcaExperiment.norm_product_above
#print axioms KingDimcaExperiment.semialgebraic_product_ends
#print axioms KingDimcaExperiment.realization_of_compact_arcs
