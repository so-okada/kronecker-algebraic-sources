import KroneckerBLMMREulerCover

/-!
# Euler additivity on a finite open cover

Apply Mayer–Vietoris to the base and the two inverse images. The
correction from an overlap splits by the same rule as the two open
sets. Induction then passes the rule from intersections to the cover.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment

variable {X A V : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace V]

def SplitEuler (a : A → X) (v : V → X) (U : Set X) : Prop :=
  ∃ i j : ℤ, HasEuler U (i+j) ∧ HasEuler (a ⁻¹' U : Set A) i ∧ HasEuler (v ⁻¹' U : Set V) j

private theorem split_union {a : A → X} {v : V → X} (ha : Continuous a) (hv : Continuous v)
    {O P : Set X} (ho : IsOpen O) (hp : IsOpen P)
    (hO : SplitEuler a v O) (hP : SplitEuler a v P) (hI : SplitEuler a v (O ∩ P)) :
    SplitEuler a v (O ∪ P) := by
  obtain ⟨i,j,hx,ha₁,hv₁⟩ := hO
  obtain ⟨k,l,hy,ha₂,hv₂⟩ := hP
  obtain ⟨r,s,hz,ha₃,hv₃⟩ := hI
  refine ⟨i + k - r,j + l - s,?_,?_,?_⟩
  · rw [show i + k - r + (j + l - s) = (i + j) + (k + l) - (r + s) by ring]
    exact union_euler ho hp hx hy hz
  · rw [Set.preimage_inter] at ha₃
    rw [Set.preimage_union]
    exact union_euler (ho.preimage ha) (hp.preimage ha) ha₁ ha₂ ha₃
  · rw [Set.preimage_inter] at hv₃
    rw [Set.preimage_union]
    exact union_euler (ho.preimage hv) (hp.preimage hv) hv₁ hv₂ hv₃

private theorem split_finset {ι : Type} (a : A → X) (v : V → X)
    (ha : Continuous a) (hv : Continuous v) (U : ι → Set X) (s : Finset ι)
    (ho : ∀ i, IsOpen (U i))
    (h : ∀ t : Finset ι, t.Nonempty → SplitEuler a v (⋂ j ∈ t, U j : Set X)) :
    SplitEuler a v (⋃ j ∈ s, U j) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [show (⋃ j ∈ (∅ : Finset ι), U j) = ∅ by simp]
    refine ⟨0,0,?_,?_,?_⟩
    · rw [add_zero]
      exact empty_euler _
    · rw [Set.preimage_empty]
      exact empty_euler _
    · rw [Set.preimage_empty]
      exact empty_euler _
  | @insert i s _ ih =>
    have hU : SplitEuler a v (U i) := by
      have h₁ := h {i} (Finset.singleton_nonempty i)
      have he : (⋂ j ∈ ({i} : Finset ι), U j) = U i := by ext x; simp
      rw [he] at h₁
      exact h₁
    have hV : IsOpen (⋃ j ∈ s, U j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
    have hsub : ∀ t : Finset ι, t.Nonempty → SplitEuler a v (⋂ j ∈ t, U i ∩ U j) := by
      intro t ht
      have he : (⋂ j ∈ t, U i ∩ U j) = ⋂ j ∈ insert i t, U j := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
        constructor
        · intro hx j hj
          rcases hj with rfl | hj
          · obtain ⟨l,hl⟩ := ht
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
      · rintro ⟨j,hj,hxi,hxj⟩
        exact ⟨hxi,j,hj,hxj⟩
      · rintro ⟨hxi,j,hj,hxj⟩
        exact ⟨j,hj,hxi,hxj⟩
    rw [he] at hI
    rw [show (⋃ j ∈ insert i s, U j) = U i ∪ ⋃ j ∈ s, U j by simp]
    exact split_union ha hv (ho i) hV hU (ih U ho h) hI

/-- If the two inverse images account for the Euler characteristic on
every nonempty family of patches, they do so on the whole space. -/
theorem split_cover {ι : Type} [Fintype ι] (a : A → X) (v : V → X)
    (ha : Continuous a) (hv : Continuous v) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ s : Finset ι, s.Nonempty → SplitEuler a v (⋂ i ∈ s, U i : Set X)) :
    ∃ i j : ℤ, HasEuler X (i+j) ∧ HasEuler A i ∧ HasEuler V j := by
  classical
  have he : (⋃ i ∈ (Finset.univ : Finset ι), U i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hu x
    simp only [Set.mem_iUnion]
    exact ⟨i,Finset.mem_univ i,hi⟩
  have hs := split_finset a v ha hv U Finset.univ ho h
  rw [he] at hs
  obtain ⟨i,j,hx,hA,hV⟩ := hs
  rw [Set.preimage_univ] at hA hV
  exact ⟨i,j,transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph X).symm hx,
    transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph A).symm hA,
    transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph V).symm hV⟩

end BLMMRPrimitive.Flags
