import KroneckerReinekeExpansionCharacter
import KroneckerReinekeCoordinates
import Mathlib.Algebra.MvPolynomial.Monad

/-! The expansion is affine linear in the arrow coordinates. Pullback
multiplies character degrees by the common total dimension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Expansion
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open Reineke.Bipartite
attribute [local instance] Classical.decEq

open Reineke.Coordinates MvPolynomial
variable (D : Datum)

def entryPoly (u : Fin (total (R D))) (v : Fin (total (L D))) :
    Labels D → MvPolynomial (Entry D) ℂ
  | .inl e => C (LinearMap.toMatrix' (block D 0 (.inl e)) u v)
  | .inr ⟨a,i,j⟩ =>
    ∑ k : Fin (D.dimension (D.source a)), (∑ l : Fin (D.dimension (D.target a)),
      C (LinearMap.toMatrix' (incl D (D.target a) j) u l) * MvPolynomial.X (⟨a,l,k⟩ : Entry D)) *
      C (LinearMap.toMatrix' (proj D (D.source a) i) k v)

def substitution (k : Entry (Expansion.target D)) :=
  entryPoly D k.2.1 k.2.2 ((label D).symm k.1)

theorem eval_block (M : Fam D) (u : Fin (total (R D))) (v : Fin (total (L D))) (e : Labels D) :
    eval (entries (D := D) M) (entryPoly D u v e) = LinearMap.toMatrix' (block D M e) u v := by
  rcases e with l | ⟨a,i,j⟩
  · rcases l with ⟨w,i,j⟩
    simp only [entryPoly,eval_C,block]
  · simp only [block,arrow,LinearMap.toMatrix'_comp,Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]
    rw [← Matrix.mul_assoc]
    simp only [entryPoly,map_sum,map_mul,eval_C,eval_X,Matrix.mul_apply,entries]

theorem eval_entry (M : Fam D) (k : Entry (Expansion.target D)) :
    eval (entries (D := D) M) (substitution D k) =
      entries (D := Expansion.target D) (pack D M) k :=
  eval_block D M k.2.1 k.2.2 ((label D).symm k.1)

def restrictPoly := MvPolynomial.aeval (R := ℂ) (substitution D)

theorem eval_restrict (M : Fam D) (f : MvPolynomial (Entry (Expansion.target D)) ℂ) :
    value (D := D) (restrictPoly D f) M =
      value (D := Expansion.target D) f (pack D M) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [value,restrictPoly]
  | add f g hf hg =>
    unfold value at *
    rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    unfold value at *
    rw [map_mul,map_mul,map_mul,hf]
    simp only [restrictPoly,MvPolynomial.aeval_X,eval_X,eval_entry]

def restrictForm (hb : Balanced D) {n : ℕ} (f : Form (Expansion.target D) n) :
    Form D (total (L D) * n) where
  poly := restrictPoly D f.poly
  law g M := by
    rw [eval_restrict,eval_restrict,← covariance,f.law]
    change (↑(chi (Expansion.target D) (packedGauge D M g) ^ n) : ℂ) * _ =
      (↑(chi D g ^ (total (L D) * n)) : ℂ) * _
    rw [character_eq D M g hb,pow_mul]

end Reineke.Expansion
