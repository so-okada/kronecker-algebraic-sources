import KroneckerBLMMRFlagOpenPull
import KroneckerBLMMRFlagOpenPush
import KroneckerBLMMRFlagOrbitPieces

/-!
# Openness of the filtered stable locus

At each flag step add a vertex mapping into the corresponding central
vertex by the fixed inclusion. An invariant pair together with subspaces
in the step intersections is a subrepresentation of this finite quiver.
Closedness for prescribed dimensions therefore applies to the simultaneous
rank conditions. In the two adjacent chambers this identifies the common
open quotient and the two closed extension quotients.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler Topology

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {x c y : ℚ}

theorem isClosed_profile (θ : Parameter) (e : TestVertex θ → ℕ) :
    IsClosed {A : Blocks m R R | TestProfile θ A e} := by
  have he : {A : Blocks m R R | TestProfile θ A e} =
      testFamily θ ⁻¹' KingDimcaExperiment.subrepDimensionLocus
        (testSource m θ) (testTarget m θ) (testDim θ R) e := by
    ext A
    exact ⟨subrep_of_profile θ A e,profile_of_subrep θ A e⟩
  rw [he]
  exact (KingDimcaExperiment.isClosed_subrepDimensionLocus _ _ _ _).preimage
    (continuous_testFamily θ)

theorem isOpen_parameter (θ : Parameter) :
    IsOpen {A : Blocks m R R | θ.Stable A} :=
  stable_open_of_profiles θ (isClosed_profile θ)

theorem isOpen_locus (m : ℕ) (hw : Decreasing L w) (hr : R ∈ family L) (x : ℚ) :
    IsOpen (locus m w x R) := by
  obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw x (slope w x R)
  have he : locus m w x R = {A : Blocks m R R | θ.Stable A} := by
    ext A
    exact (hθ R hr rfl A).symm
  rw [he]
  exact isOpen_parameter θ

theorem regular_neighbors (L : Finset Label) (w : Label → ℚ) (c : ℚ) :
    ∃ x y : ℚ, x < c ∧ c < y ∧ x ∉ times L w ∧ y ∉ times L w ∧
      Clear L w x c ∧ Clear L w c y := by
  let A := insert (c-1) ((times L w).filter (fun t => t < c))
  let B := insert (c+1) ((times L w).filter (fun t => c < t))
  have ha : A.Nonempty := ⟨c-1,Finset.mem_insert_self _ _⟩
  have hb : B.Nonempty := ⟨c+1,Finset.mem_insert_self _ _⟩
  have hl : A.max' ha < c := by
    rcases Finset.mem_insert.mp (A.max'_mem ha) with h | h
    · linarith
    · exact (Finset.mem_filter.mp h).2
  have hr : c < B.min' hb := by
    rcases Finset.mem_insert.mp (B.min'_mem hb) with h | h
    · linarith
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨x,hx,hxc⟩ := exists_between hl
  obtain ⟨y,hcy,hy⟩ := exists_between hr
  have left (t : ℚ) (ht : t ∈ times L w) (h : t < c) : t < x :=
    lt_of_le_of_lt (Finset.le_max' A t
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht,h⟩))) hx
  have right (t : ℚ) (ht : t ∈ times L w) (h : c < t) : y < t :=
    lt_of_lt_of_le hy (Finset.min'_le B t
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht,h⟩)))
  exact ⟨x,y,hxc,hcy,fun h => (lt_irrefl x) (left x h hxc),
    fun h => (lt_irrefl y) (right y h hcy),
    fun t ht h₁ h₂ => (left t ht h₂).not_ge h₁.le,
    fun t ht h₁ h₂ => (right t ht h₁).not_ge h₂.le⟩

theorem open_sides (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (hr : rate T < rate S) :
    IsOpen (side m w c (S ∪ T) S) ∧ IsOpen (side m w c (S ∪ T) T) := by
  obtain ⟨x,y,hxc,hcy,hx,hy,h₁,h₂⟩ := regular_neighbors L w c
  have hst : S ∪ T ∈ family L := by
    obtain ⟨hs, hne⟩ := mem_family.mp ht.1
    exact mem_family.mpr ⟨Finset.union_subset hs (mem_family.mp ht.2.1).1,
      hne.mono Finset.subset_union_left⟩
  obtain ⟨he,hf⟩ := adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht hr
  rw [← he,← hf]
  exact ⟨isOpen_locus m hw hst y,isOpen_locus m hw hst x⟩

end BLMMRPrimitive.Flags
end
