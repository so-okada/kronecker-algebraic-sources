import KingWalterMayerVietoris

/-!
# Euler multiplication on a finite open cover

Apply Mayer–Vietoris to an open union and its inverse image together.
If the same multiplier works on every intersection indexed by a
nonempty finite family, it works on the entire cover.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def Multiplies (f : Y → X) (k : ℤ) (S : Set X) : Prop :=
  ∃ e : ℤ, HasEuler S e ∧ HasEuler (f ⁻¹' S : Set Y) (k * e)

private theorem multiplier_union {f : Y → X} (hf : Continuous f) {k : ℤ} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : Multiplies f k U) (hv : Multiplies f k V)
    (hi : Multiplies f k (U ∩ V)) : Multiplies f k (U ∪ V) := by
  obtain ⟨u, huX, huY⟩ := hu
  obtain ⟨v, hvX, hvY⟩ := hv
  obtain ⟨i, hiX, hiY⟩ := hi
  refine ⟨u + v - i, union_euler ho hp huX hvX hiX, ?_⟩
  rw [Set.preimage_inter] at hiY
  rw [Set.preimage_union, mul_sub, mul_add]
  exact union_euler (ho.preimage hf) (hp.preimage hf) huY hvY hiY

private theorem multiplier_finset {ι : Type} (f : Y → X) (hf : Continuous f)
    (k : ℤ) (U : ι → Set X) (s : Finset ι) (ho : ∀ i, IsOpen (U i))
    (h : ∀ t : Finset ι, t.Nonempty → Multiplies f k (⋂ j ∈ t, U j)) :
    Multiplies f k (⋃ j ∈ s, U j) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [show (⋃ j ∈ (∅ : Finset ι), U j) = ∅ by simp]
    refine ⟨0, empty_euler _, ?_⟩
    rw [Set.preimage_empty, mul_zero]
    exact empty_euler _
  | @insert i s _ ih =>
    have hU : Multiplies f k (U i) := by
      have h₁ := h {i} (Finset.singleton_nonempty i)
      have he : (⋂ j ∈ ({i} : Finset ι), U j) = U i := by ext x; simp
      rw [he] at h₁
      exact h₁
    have hV : IsOpen (⋃ j ∈ s, U j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
    have hsub : ∀ t : Finset ι, t.Nonempty → Multiplies f k (⋂ j ∈ t, U i ∩ U j) := by
      intro t ht
      have he : (⋂ j ∈ t, U i ∩ U j) = ⋂ j ∈ insert i t, U j := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
        constructor
        · intro hx j hj
          rcases hj with rfl | hj
          · obtain ⟨l, hl⟩ := ht
            exact (hx l hl).1
          · exact (hx j hj).2
        · intro hx j hj
          exact ⟨hx i (Or.inl rfl), hx j (Or.inr hj)⟩
      rw [he]
      exact h (insert i t) (Finset.insert_nonempty _ _)
    have hI := ih (fun j => U i ∩ U j) (fun j => (ho i).inter (ho j)) hsub
    have he : (⋃ j ∈ s, U i ∩ U j) = (U i ∩ ⋃ j ∈ s, U j : Set X) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨j, hj, hxi, hxj⟩
        exact ⟨hxi, j, hj, hxj⟩
      · rintro ⟨hxi, j, hj, hxj⟩
        exact ⟨j, hj, hxi, hxj⟩
    rw [he] at hI
    rw [show (⋃ j ∈ insert i s, U j) = U i ∪ ⋃ j ∈ s, U j by simp]
    exact multiplier_union hf (ho i) hV hU (ih U ho h) hI

/-- A common Euler multiplier on the intersections of a finite open cover
gives the same multiplier on the total space, including an empty cover. -/
theorem cover_multiplier {ι : Type} [Fintype ι] (f : Y → X) (hf : Continuous f)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃ i, x ∈ U i) (k : ℤ)
    (h : ∀ s : Finset ι, s.Nonempty → ∃ e : ℤ, HasEuler (⋂ i ∈ s, U i : Set X) e ∧
      HasEuler (f ⁻¹' (⋂ i ∈ s, U i) : Set Y) (k * e)) :
    ∃ e : ℤ, HasEuler X e ∧ HasEuler Y (k * e) := by
  classical
  have he : (⋃ i ∈ (Finset.univ : Finset ι), U i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := hu x
    simp only [Set.mem_iUnion]
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hm := multiplier_finset f hf k U Finset.univ ho h
  rw [he] at hm
  obtain ⟨e, hx, hy⟩ := hm
  rw [Set.preimage_univ] at hy
  exact ⟨e, transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph X).symm hx,
    transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph Y).symm hy⟩

end BLMMRPrimitive.Flags
