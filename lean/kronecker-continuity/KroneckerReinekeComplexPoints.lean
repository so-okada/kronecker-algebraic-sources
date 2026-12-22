import KroneckerReinekeProjEvaluation

/-! The structure map to Spec ℂ, the underlying complex points and
their topology from ordinary complex values on standard opens.

These charts enter the stable-image comparison in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory AlgebraicGeometry

namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli

variable {D : Datum} {n : ℕ}

theorem eval_scalar (M : Matrices D) (c : ℂ) :
    eval M (algebraMap ℂ (Ring D) c) = c := by
  change MvPolynomial.eval _ (Polynomial.eval 1 (Polynomial.C (MvPolynomial.C c))) = _
  rw [Polynomial.eval_C,MvPolynomial.eval_C]

theorem scalar_mem (D : Datum) (z : ℂ) : algebraMap ℂ (Ring D) z ∈ grade D 0 := by
  intro i hi
  change (Polynomial.C (MvPolynomial.C z) : Polynomial (Poly D)).coeff i = 0
  exact Polynomial.coeff_C_of_ne_zero hi

def scalars (D : Datum) : ℂ →+* grade D 0 where
  toFun c := ⟨_,scalar_mem D c⟩
  map_zero' := Subtype.ext (map_zero (algebraMap ℂ (Ring D)))
  map_one' := Subtype.ext (map_one (algebraMap ℂ (Ring D)))
  map_add' x y := Subtype.ext (map_add (algebraMap ℂ (Ring D)) x y)
  map_mul' x y := Subtype.ext (map_mul (algebraMap ℂ (Ring D)) x y)

def base (D : Datum) : scheme D ⟶ Cpt :=
  @baseMap (Ring D) (inferInstanceAs (CommRing (Ring D))) (grade D) (inferInstanceAs (GradedRing (grade D))) (scalars D)

theorem over_complex (M : Matrices D) (h : Visible M) :
    morphism M h ≫ base D = 𝟙 Cpt :=
  @section_over (Ring D) (inferInstanceAs (CommRing (Ring D))) (grade D) (inferInstanceAs (GradedRing (grade D))) (eval M) (@supported D M h) (scalars D) (eval_scalar M)

theorem vanishes (M : Matrices D) (h : Visible M)
    {r : Ring D} (hr : r ∈ grade D n) :
    r ∈ (point M h).asHomogeneousIdeal ↔ eval M r = 0 := by
  obtain ⟨k,hk,f,hf⟩ := id h
  have hu := avoids M h hk (homogeneous_mem f)
  rw [eval_form] at hu
  have hz := avoids M h (Nat.add_pos_right n hk) (SetLike.mul_mem_graded hr (homogeneous_mem f))
  have hn := hu.mpr hf
  rw [map_mul, eval_form] at hz
  have hp := (point M h).isPrime
  change homogeneous f ∉ (point M h).asHomogeneousIdeal.toIdeal at hn
  change r * homogeneous f ∉ (point M h).asHomogeneousIdeal.toIdeal ↔ _ at hz
  rw [hp.mul_mem_iff_mem_or_mem, or_iff_left hn, ne_eq, mul_eq_zero, or_iff_left hf] at hz
  exact not_iff_not.mp hz

theorem point_ext {M N : Matrices D} {h : Visible M} {k : Visible N}
    (H : ∀ i (f : Form D i), readForm f M = 0 ↔ readForm f N = 0) :
    point M h = point N k := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  apply DirectSum.AddSubmonoidClass.IsHomogeneous.ext
    (point M h).asHomogeneousIdeal.isHomogeneous (point N k).asHomogeneousIdeal.isHomogeneous
  intro i r hr
  change r ∈ (point M h).asHomogeneousIdeal ↔ r ∈ (point N k).asHomogeneousIdeal
  rw [vanishes M h hr,vanishes N k hr,← recover hr,eval_form,eval_form]
  exact H _ _

end Reineke.King
