import KroneckerReinekeCoordinates
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The graded semi-invariant algebra inside the polynomial ring in
a grading variable. Its coefficient of degree n transforms by χⁿ.
The grading is internal, so Mathlib's scheme Proj applies to this ring.

For §2.1, see King (1994), §2 and Reineke, §§3.3–3.4. The power of
the character determines the homogeneous degree in the ring defining Proj.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerRingQuiverFamilies
open Polynomial DirectSum

abbrev Poly (D : Datum) := MvPolynomial (Entry D) ℂ

/-- Section 2.1. King's semi-invariant ring S with the degree recorded by a polynomial variable. -/
def algebra (D : Datum) : Subalgebra ℂ (Polynomial (Poly D)) where
  carrier := {p | ∀ n (g : Gauge D.dimension ℂ) (M : Ambient D),
    value (D := D) (p.coeff n) (gauge D.source D.target D.dimension g M) =
      (Coordinates.factor (D := D) g n : ℂ) * value (D := D) (p.coeff n) M}
  zero_mem' := by intros n g M; simp [value]
  one_mem' := by
    intro n g M
    by_cases h : n = 0 <;> simp [coeff_one,h,value,Coordinates.factor]
  add_mem' := by
    intro p q hp hq n g M
    simp only [Set.mem_ofPred_eq,value] at hp hq
    simp only [coeff_add,value,map_add,hp n g M,hq n g M,mul_add]
  mul_mem' := by
    intro p q hp hq n g M
    simp only [Set.mem_ofPred_eq,value] at hp hq
    simp only [coeff_mul,value,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [map_mul,map_mul,hp _ g M,hq _ g M]
    have hf : (Coordinates.factor (D := D) g n : ℂ) =
        (Coordinates.factor (D := D) g ij.1 : ℂ) * (Coordinates.factor (D := D) g ij.2 : ℂ) := by
      rw [← Finset.mem_antidiagonal.mp hij]
      simp [Coordinates.factor,pow_add]
    rw [hf]
    ring
  algebraMap_mem' := by
    intro z n g M
    change value (D := D) ((C (MvPolynomial.C z)).coeff n) _ =
      _ * value (D := D) ((C (MvPolynomial.C z)).coeff n) _
    by_cases h : n = 0 <;> simp [coeff_C,h,value,Coordinates.factor]

abbrev Ring (D : Datum) := ↥(algebra D)

/-- The component of S on which the change of basis acts by the nth power of King's character. -/
def grade (D : Datum) (n : ℕ) : AddSubgroup (Ring D) where
  carrier := {p | ∀ i, i ≠ n → p.val.coeff i = 0}
  zero_mem' := by intro i _; exact coeff_zero _
  add_mem' := by
    intro p q hp hq i hi
    change (p.val + q.val).coeff i = 0
    rw [coeff_add,hp i hi,hq i hi,add_zero]
  neg_mem' := by
    intro p hp i hi
    change (-p.val).coeff i = 0
    rw [coeff_neg,hp i hi,neg_zero]

variable {D : Datum} {n : ℕ}

def homogeneous (f : Form D n) : Ring D :=
  ⟨monomial n f.poly, by
    intro i g M
    by_cases hi : i = n
    · subst i
      simpa only [coeff_monomial,Finsupp.single_eq_same] using f.law g M
    · simp [Finsupp.single_eq_of_ne hi,value]⟩

theorem homogeneous_mem (f : Form D n) : homogeneous f ∈ grade D n := by
  intro i hi
  change (monomial n f.poly).coeff i = 0
  simp [Finsupp.single_eq_of_ne hi]

def extract (p : Ring D) (i : ℕ) : Form D i := ⟨p.val.coeff i,p.property i⟩

theorem recover {p : Ring D} (h : p ∈ grade D n) : homogeneous (extract p n) = p := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  change (monomial n (p.val.coeff n)).coeff i = p.val.coeff i
  by_cases hi : i = n
  · simp [hi]
  · simp [Finsupp.single_eq_of_ne hi,h i hi]

instance (D : Datum) : SetLike.GradedMonoid (grade D) where
  one_mem := by
    intro i hi
    change (1 : Polynomial (Poly D)).coeff i = 0
    simp [coeff_one,hi]
  mul_mem := by
    intro i j p q hp hq k hk
    change (p.val * q.val).coeff k = 0
    rw [← show (homogeneous (extract p i)).val = p.val from congrArg Subtype.val (recover hp),
      ← show (homogeneous (extract q j)).val = q.val from congrArg Subtype.val (recover hq)]
    change (monomial i (p.val.coeff i) * monomial j (q.val.coeff j)).coeff k = 0
    rw [monomial_mul_monomial, coeff_monomial, Finsupp.single_eq_of_ne hk]

theorem component (p : ⨁ i, grade D i) (n : ℕ) :
    (DirectSum.coeAddMonoidHom (grade D) p).val.coeff n = (p n).val.val.coeff n := by
  induction p using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : n = i
    · subst i
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      exact (x.property n h).trans (coeff_zero _).symm
  | add x y hx hy =>
    rw [map_add]
    change ((DirectSum.coeAddMonoidHom (grade D) x).val +
      (DirectSum.coeAddMonoidHom (grade D) y).val).coeff n =
      ((x n).val.val + (y n).val.val).coeff n
    rw [coeff_add,coeff_add,hx,hy]

theorem internal (D : Datum) : DirectSum.IsInternal (grade D) := by
  classical
  constructor
  · intro x y h
    apply DirectSum.ext
    intro i
    apply Subtype.ext
    rw [← recover (x i).property, ← recover (y i).property]
    have he : (x i).val.val.coeff i = (y i).val.val.coeff i := by
      rw [← component,← component,h]
    simp only [extract, he]
  · intro p
    let u : ∀ i, grade D i := fun i => ⟨_,homogeneous_mem (extract p i)⟩
    refine ⟨∑ i ∈ p.val.support, DirectSum.of (fun j => grade D j) i (u i),?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    apply Subtype.ext
    change (algebra D).val (∑ i ∈ p.val.support, (u i).val) = p.val
    rw [map_sum]
    exact sum_monomial_eq p.val

noncomputable instance (D : Datum) : GradedRing (grade D) where
  toGradedMonoid := inferInstance
  toDecomposition := (internal D).chooseDecomposition

/-- Section 2.1. Proj of King's graded ring S, the ambient scheme for the stable image. -/
def scheme (D : Datum) := AlgebraicGeometry.Proj (grade D)

end Reineke.King
