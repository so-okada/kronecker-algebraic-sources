import KroneckerReinekeBipartiteCharacter
import KroneckerReinekeCoordinates
import Mathlib.Algebra.MvPolynomial.Monad

/-! Polynomial pullback along zero padding preserves the full character degree. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {m : ℕ}
open KroneckerReflectionPairModel
variable {s t : Dim m}

open Reineke.Coordinates MvPolynomial

def entryPoly (s t : Dim m) (e : Fin m × Fin m) (u : Fin (total t)) (v : Fin (total s)) :
    MvPolynomial (Entry (data s t)) ℂ :=
  ∑ k : Fin (s e.1), (∑ l : Fin (t e.2),
    C (LinearMap.toMatrix' (put t e.2) u l) * X (⟨(e.2,e.1),l,k⟩ : Entry (data s t))) *
      C (LinearMap.toMatrix' (cut s e.1) k v)

def substitution (s t : Dim m) (k : Entry (K s t)) :=
  entryPoly s t ((label m).symm k.1) k.2.1 k.2.2

theorem eval_entry (M : Fam (data s t)) (k : Entry (K s t)) :
    eval (entries (D := data s t) M) (substitution s t k) =
      entries (D := K s t) (pack M) k := by
  let e := (label m).symm k.1
  change eval (entries (D := data s t) M) (entryPoly s t e k.2.1 k.2.2) =
    LinearMap.toMatrix' (padded M e) k.2.1 k.2.2
  unfold padded arrow
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin,
    ← Matrix.mul_assoc]
  simp only [entryPoly,map_sum,map_mul,eval_C,eval_X,Matrix.mul_apply,entries]
  rfl

def restrictPoly (s t : Dim m) := MvPolynomial.aeval (R := ℂ) (substitution s t)

theorem eval_restrict (M : Fam (data s t)) (f : MvPolynomial (Entry (K s t)) ℂ) :
    value (D := data s t) (restrictPoly s t f) M =
      value (D := K s t) f (pack M) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [value,restrictPoly]
  | add f g hf hg =>
    unfold value at *
    rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    unfold value at *
    rw [map_mul,map_mul,map_mul,hf]
    simp only [restrictPoly,MvPolynomial.aeval_X,eval_X,eval_entry]

def restrictForm {n : ℕ} (f : Form (K s t) n) : Form (data s t) n where
  poly := restrictPoly s t f.poly
  law g M := by
    rw [eval_restrict,eval_restrict,← covariance,f.law]
    change (↑(chi (K s t) (packedGauge M g) ^ n) : ℂ) * _ =
      (↑(chi (data s t) g ^ n) : ℂ) * _
    rw [character_eq]
end Reineke.Bipartite
