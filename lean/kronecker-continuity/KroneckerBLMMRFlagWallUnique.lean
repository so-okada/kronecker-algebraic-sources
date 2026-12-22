import KroneckerBLMMRFlagTie
import KroneckerBLMMRFlagWeightZero
import KroneckerBLMMRFlagModular

/-!
# Uniqueness of the subobject at a changed point

The invariant subspaces of wall slope are closed under sum and
intersection, allowing the two extreme pairs. On a changed locus
there is only one possible proper nonzero jump set. Two different
subobjects would therefore be complementary with the same dimension
vector, which transversality excludes.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

def WallSubobject (w : Label → ℚ) (c : ℚ) (A : Blocks m R R) (U : Spaces R) : Prop :=
  Invariant A U ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧ slope w c (jumps U) = slope w c R

theorem eq_of_le_of_jumps {U V : Spaces R} (h : U ≤ V) (he : jumps U = jumps V) :
    U = V := by
  funext t
  apply Submodule.eq_of_le_of_finrank_eq (h t)
  rw [← size_jumps U t, ← size_jumps V t, he]

theorem unique_wall_subobject {A : Blocks m R R} {U V : Spaces R}
    (hw : Decreasing L w) (hr : R ⊆ L) (ha : SemistableAt w c A)
    (same : ∀ Z, WallSubobject w c A Z → jumps Z = T)
    (hd : ¬ ∀ t, size t R = size t T + size t T)
    (hu : WallSubobject w c A U) (hv : WallSubobject w c A V) : U = V := by
  obtain ⟨θ,hθ,hz⟩ := ha.has_weight hw hr
  have hi := hu.1.inf hv.1
  have hs := hu.1.sup hv.1
  have he := θ.supermodular U V
  rw [(hz U hu.2.1).mpr hu.2.2.2, (hz V hv.2.1).mpr hv.2.2.2] at he
  have h₁ := hθ _ hi
  have h₂ := hθ _ hs
  by_cases hk : U ⊓ V = ⊥
  · by_cases hp : U ⊔ V = ⊤
    · exfalso
      apply hd
      intro t
      have h : finrank ℂ ((U ⊔ V) t) + finrank ℂ ((U ⊓ V) t) =
          finrank ℂ (U t) + finrank ℂ (V t) :=
        Submodule.finrank_sup_add_finrank_inf_eq (U t) (V t)
      rw [hp,hk,← size_jumps U t,← size_jumps V t,same U hu,same V hv] at h
      simpa [size,Fibre] using h
    · have hn : U ⊔ V ≠ ⊥ := fun h => hu.2.1 (bot_unique (le_sup_left.trans h.le))
      have hj := same (U ⊔ V) ⟨hs,hn,hp,(hz _ hn).mp (by omega)⟩
      exact (eq_of_le_of_jumps le_sup_left ((same U hu).trans hj.symm)).trans
        (eq_of_le_of_jumps le_sup_right ((same V hv).trans hj.symm)).symm
  · have hp : U ⊓ V ≠ ⊤ := fun h => hu.2.2.1 (top_unique (h.ge.trans inf_le_left))
    have hj := same (U ⊓ V) ⟨hi,hk,hp,(hz _ hk).mp (by omega)⟩
    exact (eq_of_le_of_jumps inf_le_left (hj.trans (same U hu).symm)).symm.trans
      (eq_of_le_of_jumps inf_le_right (hj.trans (same V hv).symm))

theorem unique_changed_subobject {A : Blocks m (S ∪ T) (S ∪ T)}
    (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T) (hr : rate S ≠ rate T)
    (ha : A ∈ side m w c (S ∪ T) S \ side m w c (S ∪ T) T) :
    (∃! U, WallSubobject w c A U) ∧ (∀ U, WallSubobject w c A U → jumps U = T) := by
  rw [changed_locus] at ha
  obtain ⟨hs,hnot,U,hi,hn,hp,hj⟩ := ha
  have h : WallSubobject w c A U :=
    ⟨hi,hn,hp,by rw [hj]; exact ht.right_slope⟩
  have same : ∀ Z, WallSubobject w c A Z → jumps Z = T := by
    intro Z hz
    exact (ht.equal_part hg (jumps_nonempty hz.2.1) (jumps_subset Z)
      (jumps_proper hz.2.2.1) hz.2.2.2).resolve_left
        (fun he => hnot ⟨Z,hz.1,hz.2.1,hz.2.2.1,he⟩)
  have hd : ¬ ∀ t, size t (S ∪ T) = size t T + size t T := by
    intro hdim
    apply rate_distinct_sizes hr
    intro t
    exact Nat.add_right_cancel ((size_union ht.2.2.1 t).symm.trans (hdim t))
  have hL := Finset.union_subset (mem_family.mp ht.1).1 (mem_family.mp ht.2.1).1
  exact ⟨⟨U,h,fun _ hv => unique_wall_subobject hw hL hs same hd hv h⟩,same⟩

end BLMMRPrimitive.Flags
