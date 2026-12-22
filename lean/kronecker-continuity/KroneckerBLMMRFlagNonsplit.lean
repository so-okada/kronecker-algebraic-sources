import KroneckerBLMMRFlagSemistable
import KroneckerBLMMRFlagSplit

/-!
# The changed locus consists exactly of nonsplit filtered extensions

The formulation uses invariant subspaces with their original flags.
The two stability tests run below and above the distinguished subspace.
Splitting means that the invariant complement splits every flag step.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

def nonsplit (m : ℕ) (w : Label → ℚ) (c : ℚ) (R T : Finset Label) : Set (Blocks m R R) :=
  {A | ∃ U : Spaces R, jumps U = T ∧ StableFactors w c A U ∧
    ¬ ∃ V : Spaces R, Invariant A V ∧ FilteredComplement U V}

theorem changed_eq_nonsplit (m : ℕ) (hw : Decreasing L w)
    (hg : Generic L w) (ht : Tied L w c S T) :
    side m w c (S ∪ T) S \ side m w c (S ∪ T) T = nonsplit m w c (S ∪ T) T := by
  have hr : S ∪ T ⊆ L := Finset.union_subset (mem_family.mp ht.1).1 (mem_family.mp ht.2.1).1
  ext A
  constructor
  · intro ha
    obtain ⟨⟨U,hU,hu⟩,hj⟩ := unique_changed_subobject hw hg ht (hg.transverse ht) ha
    refine ⟨U,hj U hU,stable_factors_of_unique ha.1.1 hU hu,?_⟩
    rintro ⟨V,hi,hv⟩
    have hn : V ≠ ⊥ := by
      intro he
      have hp := hv.2.1
      rw [he,sup_bot_eq] at hp
      exact hU.2.2.1 hp
    have hp : V ≠ ⊤ := by
      intro he
      have hn' := hv.1
      rw [he,inf_top_eq] at hn'
      exact hU.2.1 hn'
    have he := hu V ⟨hi,hn,hp,hv.equal_slope hw hr hU.2.1 hn hU.2.2.2⟩
    have hz := hv.1
    rw [he,inf_idem] at hz
    exact hU.2.1 hz
  · rintro ⟨U,hj,hf,hns⟩
    obtain ⟨hs,split⟩ := hf.semistable hw hr
    rw [changed_locus]
    refine ⟨hs,?_,U,hf.1.1,hf.1.2.1,hf.1.2.2.1,hj⟩
    rintro ⟨V,hi,hn,hp,hv⟩
    have wh : WallSubobject w c A V := ⟨hi,hn,hp,by rw [hv]; exact ht.left_slope⟩
    have hne : V ≠ U := by
      intro he
      have eq : S = T := hv.symm.trans ((congrArg jumps he).trans hj)
      exact hg.transverse ht (congrArg rate eq)
    have hz := (split V wh hne).1
    apply hns
    refine ⟨V,hi,filteredComplement_of_jumps hz ?_ ?_⟩
    · rw [hj,hv]
      exact ht.2.2.1.symm
    · rw [hj,hv,Finset.union_comm]

theorem opposite_eq_nonsplit (m : ℕ) (hw : Decreasing L w)
    (hg : Generic L w) (ht : Tied L w c S T) :
    side m w c (S ∪ T) T \ side m w c (S ∪ T) S = nonsplit m w c (S ∪ T) S := by
  have ht' : Tied L w c T S := ⟨ht.2.1,ht.1,ht.2.2.1.symm,ht.2.2.2.symm⟩
  rw [Finset.union_comm S T]
  exact changed_eq_nonsplit m hw hg ht'

end BLMMRPrimitive.Flags
