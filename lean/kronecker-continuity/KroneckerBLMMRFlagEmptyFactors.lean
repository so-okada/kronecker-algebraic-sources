import KroneckerBLMMRFlagAdapted
import KroneckerBLMMRFlagSplitArrows
import KroneckerBLMMRFlagDiagonalStable
import KroneckerBLMMRFlagNonsplit

/-!
# Empty factors at a simple wall

A point in either nonsplit locus determines actual matrices in the
two stable loci. This implication uses only the slope equality, with
no genericity assumption on the other walls.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

theorem nonsplit_factors (ht : Tied L w c S T) (he : S ∪ T = R)
    {A : Blocks m R R} (ha : A ∈ nonsplit m w c R T) :
    (locus m w c S).Nonempty ∧ (locus m w c T).Nonempty := by
  obtain ⟨U,hj,hf,_⟩ := ha
  obtain ⟨d⟩ := adapted_exists ht.2.2.1 he hj
  obtain ⟨B,C,u,h⟩ := d.triangular hf.1.1
  obtain ⟨hb,hc⟩ := (h.stable_iff ht he hj).mp hf
  exact ⟨⟨B,hb⟩,⟨C,hc⟩⟩

theorem empty_nonsplit_of_factor (ht : Tied L w c S T)
    (hz : ¬ ((locus m w c S).Nonempty ∧ (locus m w c T).Nonempty)) :
    nonsplit m w c (S ∪ T) T = ∅ ∧ nonsplit m w c (S ∪ T) S = ∅ := by
  constructor
  · exact Set.eq_empty_of_forall_notMem fun _ ha => hz (nonsplit_factors ht rfl ha)
  · exact Set.eq_empty_of_forall_notMem fun _ ha =>
      hz (And.symm (nonsplit_factors ht.flip (Finset.union_comm T S) ha))

end BLMMRPrimitive.Flags
