import KingDimcaProof
import Mathlib.FieldTheory.Finite.Basic

/-! A finite cover away from the diagonal in a prime cyclic permutation
representation. A strict gap in one column distinguishes a nonempty
proper subset of the rows. No two translates of its open set meet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TorusLocalization.Cyclic
open Set TauCeti MvPolynomial
attribute [local instance] Classical.decEq Classical.propDecidable
variable {p : ℕ} {J : Type}

abbrev E (p : ℕ) (J : Type) := ZMod p × J → ℝ

def shift (a : ZMod p) (x : E p J) : E p J := fun z => x (z.1 + a,z.2)

@[simp] theorem shift_zero (x : E p J) : shift 0 x = x := by
  funext z
  simp [shift]

theorem shift_add (a b : ZMod p) (x : E p J) :
    shift a (shift b x) = shift (a+b) x := by
  funext z
  simp [shift,add_assoc]

theorem continuous_shift (a : ZMod p) : Continuous (shift a : E p J → E p J) :=
  continuous_pi fun _ => continuous_apply _

def Invariant (K : Set (E p J)) := ∀ a x, shift a x ∈ K ↔ x ∈ K

theorem Invariant.inter {K L : Set (E p J)} (h : Invariant K) (g : Invariant L) :
    Invariant (K ∩ L) := fun a x => and_congr (h a x) (g a x)

theorem Invariant.union {K L : Set (E p J)} (h : Invariant K) (g : Invariant L) :
    Invariant (K ∪ L) := fun a x => or_congr (h a x) (g a x)

def piece (j : J) (S : Set (ZMod p)) : Set (E p J) :=
  {x | ∀ i : S, ∀ k : ↥(Sᶜ), x (k.val,j) < x (i.val,j)}

variable [Fact p.Prime]

theorem piece_open (j : J) (S : Set (ZMod p)) : IsOpen (piece j S) := by
  simp only [piece,ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_apply _) (continuous_apply _)

theorem piece_semi (j : J) (S : Set (ZMod p)) : IsSemialgebraic (piece j S) := by
  simp only [piece,ofPred_forall]
  refine IsSemialgebraic.iInter fun i => IsSemialgebraic.iInter fun k => ?_
  convert (isSemialgebraic_eval_le (X (i.val,j) : MvPolynomial (ZMod p × J) ℝ)
    (X (k.val,j))).compl using 1
  ext x
  simp

theorem crossing {a : ZMod p} (ha : a ≠ 0) {S : Set (ZMod p)}
    (h : S.Nonempty) (k : ↥(Sᶜ)) : ∃ i ∈ S, i + a ∉ S := by
  obtain ⟨j,hj⟩ := h
  by_contra! hn
  have he (n : ℕ) : j + n * a ∈ S := by
    induction n with
    | zero => simpa using hj
    | succ n ih => simpa [add_mul, add_assoc] using hn _ ih
  have hh := he ((k.val-j)/a).val
  rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ha,add_comm j,sub_add_cancel] at hh
  exact k.property hh

theorem separated (j : J) {S : Set (ZMod p)} (hs : S.Nonempty) (hc : Sᶜ.Nonempty)
    (x : E p J) (a b : ZMod p) (ha : shift a x ∈ piece j S) (hb : shift b x ∈ piece j S) :
    a = b := by
  by_contra h
  obtain ⟨i,hi,hout⟩ := crossing (sub_ne_zero.mpr h) hs ⟨hc.choose,hc.choose_spec⟩
  obtain ⟨k,hk,hin⟩ := crossing (sub_ne_zero.mpr h) hc ⟨hs.choose,not_not.mpr hs.choose_spec⟩
  have hin' : k + (a-b) ∈ S := not_not.mp hin
  have h₁ := ha ⟨i,hi⟩ ⟨k,hk⟩
  have h₂ := hb ⟨k+(a-b),hin'⟩ ⟨i+(a-b),hout⟩
  simp only [shift,add_assoc,sub_add_cancel] at h₁ h₂
  exact h₁.not_ge h₂.le

abbrev Cuts (p : ℕ) (J : Type) :=
  J × {S : Set (ZMod p) // S.Nonempty ∧ Sᶜ.Nonempty}

def patch (c : Cuts p J) : Set (E p J) := piece c.1 c.2.val

theorem patch_cover (x : E p J) (h : shift 1 x ≠ x) :
    ∃ c : Cuts p J, x ∈ patch c := by
  obtain ⟨⟨i,j⟩,hi⟩ := Function.ne_iff.mp h
  change x (i+1,j) ≠ x (i,j) at hi
  obtain ⟨r,h₁,h₂⟩ : ∃ r : ℝ, (∃ u, r < x (u,j)) ∧ (∃ v, x (v,j) ≤ r) := by
    rcases lt_or_gt_of_ne hi with a | a
    · exact ⟨_,⟨i,a⟩,⟨i+1,le_rfl⟩⟩
    · exact ⟨_,⟨i+1,a⟩,⟨i,le_rfl⟩⟩
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  let S := {k : ZMod p | r < x (k,j)}
  exact ⟨(j,⟨S,⟨u,hu⟩,⟨v,not_lt.mpr hv⟩⟩),
    fun i k => lt_of_le_of_lt (not_lt.mp k.property) i.property⟩

end TorusLocalization.Cyclic
