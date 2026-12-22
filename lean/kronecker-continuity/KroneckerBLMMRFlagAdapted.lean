import KroneckerBLMMRFlagPivot
import KroneckerBLMMRFlagSplitModel

/-!
# Splitting a filtered vector space at its jump labels

At each arm the pivot coordinates identify the subspace with the second
factor. Subtracting the lift of those coordinates leaves a vector supported
on the first factor. Restriction, extension by zero and the pivot lift all
preserve every step, giving a filtered splitting.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {R S T : Finset Label} {U : Spaces R}

private def readArm (hs : S ⊆ R) (t : Bool) : Fibre R t →ₗ[ℂ] Fibre S t where
  toFun x i := x ⟨i.val, Finset.mem_filter.mpr
    ⟨hs (Finset.mem_filter.mp i.property).1, (Finset.mem_filter.mp i.property).2⟩⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def fillArm (R : Finset Label) {t : Bool} (y : Fibre S t) : Fibre R t :=
  fun j => if h : j.val ∈ part t S then y ⟨j.val,h⟩ else 0

private theorem readArm_step (hs : S ⊆ R) {t : Bool} {k : ℕ} {x : Fibre R t}
    (hx : x ∈ stepSpace R t k) : readArm hs t x ∈ stepSpace S t k := by
  rw [mem_stepSpace] at hx ⊢
  intro i hi
  exact hx ⟨i.val, Finset.mem_filter.mpr
    ⟨hs (Finset.mem_filter.mp i.property).1, (Finset.mem_filter.mp i.property).2⟩⟩ hi

private theorem fillArm_step (R : Finset Label) {t : Bool} {k : ℕ} {y : Fibre S t}
    (hy : y ∈ stepSpace S t k) : fillArm R y ∈ stepSpace R t k := by
  rw [mem_stepSpace] at hy ⊢
  intro j hj
  by_cases h : j.val ∈ part t S
  · rw [fillArm, dite_eq_left h]
    exact hy ⟨j.val,h⟩ hj
  · rw [fillArm, dite_eq_right h]

private theorem readArm_fill (hs : S ⊆ R) {t : Bool} (y : Fibre S t) :
    readArm hs t (fillArm R y) = y := by
  funext i
  change (if h : i.val ∈ part t S then y ⟨i.val,h⟩ else 0) = y i
  rw [dite_eq_left i.property]

private theorem readArm_fill_zero (hd : Disjoint S T) (ht : T ⊆ R)
    {t : Bool} (y : Fibre S t) : readArm ht t (fillArm R y) = 0 := by
  funext i
  have hn : i.val ∉ part t S := fun h =>
    Finset.disjoint_left.mp hd (Finset.mem_filter.mp h).1
      (Finset.mem_filter.mp i.property).1
  change (if h : i.val ∈ part t S then y ⟨i.val,h⟩ else 0) = 0
  rw [dite_eq_right hn]

private theorem fillArm_read (he : S ∪ T = R) (hs : S ⊆ R) (ht : T ⊆ R)
    {t : Bool} {x : Fibre R t} (hx : readArm ht t x = 0) :
    fillArm R (readArm hs t x) = x := by
  funext j
  by_cases h : j.val ∈ part t S
  · rw [fillArm, dite_eq_left h]
    rfl
  · have hj := Finset.mem_filter.mp j.property
    have hm : j.val ∈ S ∪ T := by rw [he]; exact hj.1
    have htj : j.val ∈ T := (Finset.mem_union.mp hm).resolve_left
      (fun h' => h (Finset.mem_filter.mpr ⟨h', hj.2⟩))
    rw [fillArm, dite_eq_right h]
    exact (congrFun hx ⟨j.val, Finset.mem_filter.mpr ⟨htj,hj.2⟩⟩).symm

private theorem adapted_arm (hd : Disjoint S T) (he : S ∪ T = R)
    (hj : jumps U = T) (t : Bool) :
    ∃ e : Fibre R t ≃ₗ[ℂ] (Fibre S t × Fibre T t),
      (∀ x, x ∈ U t ↔ (e x).1 = 0) ∧
      ∀ k x, x ∈ stepSpace R t k ↔
        (e x).1 ∈ stepSpace S t k ∧ (e x).2 ∈ stepSpace T t k := by
  obtain ⟨p,hp,hstep⟩ := pivot_restriction hj t
  have hs : S ⊆ R := by
    rw [← he]
    exact fun _ h => Finset.mem_union.mpr (.inl h)
  have ht : T ⊆ R := by
    rw [← he]
    exact fun _ h => Finset.mem_union.mpr (.inr h)
  let L : Fibre T t →ₗ[ℂ] Fibre R t := (U t).subtype.comp p.symm.toLinearMap
  have hres (x : U t) : readArm ht t x.val = p x := by
    funext i
    exact (hp x i ⟨i.val, Finset.mem_filter.mpr
      ⟨ht (Finset.mem_filter.mp i.property).1, (Finset.mem_filter.mp i.property).2⟩⟩ rfl).symm
  have hL (z : Fibre T t) : readArm ht t (L z) = z :=
    (hres (p.symm z)).trans (p.apply_symm_apply z)
  have hLs (k : ℕ) (z : Fibre T t) (hz : z ∈ stepSpace T t k) :
      L z ∈ stepSpace R t k := by
    apply (hstep k (p.symm z)).mp
    rwa [p.apply_symm_apply]
  have hrec (x : Fibre R t) :
      fillArm R (readArm hs t (x - L (readArm ht t x))) + L (readArm ht t x) = x := by
    have hz : readArm ht t (x - L (readArm ht t x)) = 0 := by
      rw [map_sub, hL, sub_self]
    rw [fillArm_read he hs ht hz, sub_add_cancel]
  let F : Fibre R t →ₗ[ℂ] (Fibre S t × Fibre T t) :=
    ((readArm hs t).comp (LinearMap.id - L.comp (readArm ht t))).prod (readArm ht t)
  let e : Fibre R t ≃ₗ[ℂ] (Fibre S t × Fibre T t) :=
    { toFun := F
      invFun := fun y => fillArm R y.1 + L y.2
      left_inv := hrec
      right_inv := by
        rintro ⟨y,z⟩
        change (readArm hs t (fillArm R y + L z - L (readArm ht t (fillArm R y + L z))),
          readArm ht t (fillArm R y + L z)) = (y,z)
        rw [map_add (readArm ht t), readArm_fill_zero hd ht, hL, zero_add,
          add_sub_cancel_right, readArm_fill]
      map_add' := fun x y => map_add F x y
      map_smul' := fun c x => map_smul F c x }
  refine ⟨e, ?_, ?_⟩
  · intro x
    change x ∈ U t ↔ readArm hs t (x - L (readArm ht t x)) = 0
    constructor
    · intro hx
      have h : L (readArm ht t x) = x := by
        have hr : readArm ht t x = p ⟨x,hx⟩ := hres ⟨x,hx⟩
        rw [hr]
        exact congrArg Subtype.val (p.symm_apply_apply ⟨x,hx⟩)
      rw [h, sub_self, map_zero]
    · intro hx
      have h := hrec x
      have hz : fillArm R (0 : Fibre S t) = 0 := by funext j; simp [fillArm]
      rw [hx, hz, zero_add] at h
      rw [← h]
      exact (p.symm (readArm ht t x)).property
  · intro k x
    constructor
    · intro hx
      have hz := readArm_step ht hx
      exact ⟨readArm_step hs ((stepSpace R t k).sub_mem hx (hLs k _ hz)), hz⟩
    · rintro ⟨hy,hz⟩
      have hm := (stepSpace R t k).add_mem (fillArm_step R hy) (hLs k _ hz)
      rw [← show fillArm R (e x).1 + L (e x).2 = x from hrec x]
      exact hm

theorem adapted_exists (hd : Disjoint S T) (he : S ∪ T = R) (hj : jumps U = T) :
    Nonempty (Adapted R S T U) := by
  choose e hsub hstep using fun t => adapted_arm hd he hj t
  exact ⟨⟨e,hsub,hstep⟩⟩

end BLMMRPrimitive.Flags
end
