import KroneckerBLMMRFlagInduced
import KroneckerBLMMRFlagSides
import KroneckerBLMMRFlagLarge
import KroneckerBLMMRFlagEndpoint

/-!
# Stable loci in neighboring chambers

The matrix tuple is expressed in bases adapted to the flags. At a
simple wall the stable locus on either side is obtained from the
semistable locus by excluding one specified type of invariant pair.
At the positive end the flags impose no extra stability condition.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {x c y : ℚ}

def SemistableAt (w : Label → ℚ) (c : ℚ) (A : Blocks m R R) : Prop :=
  ∀ U : Spaces R, Invariant A U → U ≠ ⊥ → U ≠ ⊤ → slope w c (jumps U) ≤ slope w c R

def HasSubobject (A : Blocks m R R) (B : Finset Label) : Prop :=
  ∃ U : Spaces R, Invariant A U ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧ jumps U = B

/-- Subobjects of type B prevent stability on this side. -/
def side (m : ℕ) (w : Label → ℚ) (c : ℚ) (R B : Finset Label) : Set (Blocks m R R) :=
  {A | SemistableAt w c A ∧ ¬ HasSubobject A B}

private theorem side_eq (B : Finset Label)
    (h : ∀ J : Finset Label, J.Nonempty → J ⊆ R → J ≠ R →
      (slope w x J < slope w x R ↔ slope w c J ≤ slope w c R ∧ J ≠ B)) :
    locus m w x R = side m w c R B := by
  ext A
  change SlopeStable w x A ↔ SemistableAt w c A ∧ ¬ HasSubobject A B
  constructor
  · intro ha
    constructor
    · intro U hi hn hp
      exact ((h _ (jumps_nonempty hn) (jumps_subset U) (jumps_proper hp)).mp
        (ha U hi hn hp)).1
    · rintro ⟨U,hi,hn,hp,he⟩
      exact ((h _ (jumps_nonempty hn) (jumps_subset U) (jumps_proper hp)).mp
        (ha U hi hn hp)).2 he
  · rintro ⟨hu,hn⟩ U hi h₀ h₁
    exact (h _ (jumps_nonempty h₀) (jumps_subset U) (jumps_proper h₁)).mpr
      ⟨hu U hi h₀ h₁, fun he => hn ⟨U,hi,h₀,h₁,he⟩⟩

theorem adjacent_loci (m : ℕ) (hg : Generic L w) (hx : x ∉ times L w)
    (hy : y ∉ times L w) (hxc : x < c) (hcy : c < y)
    (h₁ : Clear L w x c) (h₂ : Clear L w c y)
    (h : Tied L w c S T) (hr : rate T < rate S) :
    locus m w x (S ∪ T) = side m w c (S ∪ T) T ∧
    locus m w y (S ∪ T) = side m w c (S ∪ T) S :=
  ⟨side_eq T (fun _ => wall_test_left hg hx hxc h₁ h hr),
    side_eq S (fun _ => wall_test_right hg hy hcy h₂ h hr)⟩

theorem changed_locus (m : ℕ) (w : Label → ℚ) (c : ℚ) (R S T : Finset Label) :
    side m w c R S \ side m w c R T =
      { A : Blocks m R R | SemistableAt w c A ∧ ¬ HasSubobject A S ∧ HasSubobject A T } := by
  ext A
  simp only [Set.mem_sdiff, side, Set.mem_ofPred_eq]
  tauto

theorem final_locus (m : ℕ) (hg : Generic L w) (hy : ∀ c ∈ times L w, c < y)
    (hc : (size false L).Coprime (size true L)) :
    locus m w y L = { A | CentralStable A } := by
  have test (U : Spaces L) (hn : U ≠ ⊥) (hp : U ≠ ⊤) :
      slope w y (jumps U) < slope w y L ↔
        slopeNumerator (size false L) (size true L) U < 0 := by
    rw [final_test hg hy hc (jumps_nonempty hn) (jumps_subset U) (jumps_proper hp),
      size_jumps, size_jumps]
    rfl
  ext A
  change SlopeStable w y A ↔ CentralStable A
  constructor
  · intro h U hi hn hp
    exact (test U hn hp).mp (h U hi hn hp)
  · intro h U hi hn hp
    exact (test U hn hp).mpr (h U hi hn hp)

end BLMMRPrimitive.Flags
end
