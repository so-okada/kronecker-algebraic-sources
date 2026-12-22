import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Tactic

/-!
# Detecting algebraicity by derivations

An element transcendental over a characteristic-zero base domain admits a
relative derivation to the fraction field sending the element to one. We lift through the dual
numbers using mathlib's formal smoothness results. See Aschenbrenner,
van den Dries and van der Hoeven, *Asymptotic Differential Algebra and
Model Theory of Transseries*, §1.9, especially Corollary 1.9.6 and Lemma 1.9.9.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY
open Polynomial TrivSqZeroExt

/-- Product rule relative to a ring homomorphism. -/
structure Diff {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) extends A →+ B where
  prod (x y : A) : toAddMonoidHom (x * y) = f x * toAddMonoidHom y + f y * toAddMonoidHom x

namespace Diff
variable {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}

instance : FunLike (Diff f) A B where
  coe D := D.toAddMonoidHom
  coe_injective D E h := by
    cases D; cases E
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (Diff f) A B where
  map_add D := D.toAddMonoidHom.map_add
  map_zero D := D.toAddMonoidHom.map_zero

theorem mul (D : Diff f) (x y : A) : D (x * y) = f x * D y + f y * D x := D.prod x y

def comp {C : Type} [CommRing C] (D : Diff f) (g : C →+* A) : Diff (f.comp g) where
  toAddMonoidHom := D.toAddMonoidHom.comp g.toAddMonoidHom
  prod x y := by change D (g (x * y)) = _; rw [map_mul]; exact D.mul _ _

@[simp] theorem comp_apply {C : Type} [CommRing C] (D : Diff f) (g : C →+* A) (x : C) :
    D.comp g x = D (g x) := rfl

end Diff

/-- An injective map from a characteristic-zero domain to a field is formally smooth. -/
private theorem smooth_field {R L : Type} [CommRing R] [IsDomain R] [CharZero R]
    [Field L] [Algebra R L] (hi : Function.Injective (algebraMap R L)) :
    Algebra.FormallySmooth R L := by
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := FractionRing.liftAlgebra R L
  have : Algebra.FormallySmooth R (FractionRing R) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth (FractionRing R) L := by
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' (FractionRing R) L
    have := hx.isAlgebraic_field
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
  exact Algebra.FormallySmooth.comp R (FractionRing R) L

/-- A lift of a characteristic-zero domain into a nilpotent extension of a
field extends to a section of the projection if its composite is injective. -/
private theorem lift_section {P L B : Type} [CommRing P] [IsDomain P] [CharZero P]
    [Field L] [CommRing B] (q : B →+* L) (hs : Function.Surjective q)
    (hn : IsNilpotent (RingHom.ker q)) (j : P →+* L) (hj : Function.Injective j)
    (e : P →+* B) (he : ∀ x, q (e x) = j x) :
    ∃ σ : L →+* B, (∀ x, q (σ x) = x) ∧ ∀ p, σ (j p) = e p := by
  let : Algebra P L := j.toAlgebra
  let : Algebra P B := e.toAlgebra
  have : Algebra.FormallySmooth P L := smooth_field hj
  let π : B →ₐ[P] L := { q with commutes' := he }
  let f := AlgHom.id P L
  let σ := Algebra.FormallySmooth.liftOfSurjective f π hs hn
  exact ⟨σ.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply f π hs hn, σ.commutes⟩

/-- Extend a dual-number lift along an embedding into a field. -/
private theorem lift_dual {P L : Type} [CommRing P] [IsDomain P] [CharZero P] [Field L]
    (j : P →+* L) (hj : Function.Injective j) (e : P →+* TrivSqZeroExt L L)
    (he : ∀ x, (e x).fst = j x) :
    ∃ σ : L →+* TrivSqZeroExt L L, (∀ x, (σ x).fst = x) ∧ ∀ p, σ (j p) = e p :=
  lift_section (fstHom L L L).toRingHom fst_surjective ⟨2, kerIdeal_sq L L⟩ j hj e he

/-- A characteristic-zero domain element annihilated by every relative derivation
to the fraction field is algebraic over the base domain. -/
theorem algebraic_of_diff {R A : Type} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [IsDomain A] [Algebra R A] (a : A)
    (h : ∀ D : Diff (algebraMap A (FractionRing A)),
      (∀ r : R, D (algebraMap R A r) = 0) → D a = 0) : IsAlgebraic R a := by
  by_contra ht
  let L := FractionRing A
  let i := algebraMap A L
  let j := i.comp (aeval (R := R) a).toRingHom
  have hj : Function.Injective j :=
    (IsFractionRing.injective A L).comp (transcendental_iff_injective.mp ht)
  let c := (inlHom L L).comp (i.comp (algebraMap R A))
  -- The polynomial variable maps to the element plus a square-zero infinitesimal.
  let e := eval₂RingHom c (inl (i a) + inr (1 : L))
  have he : ∀ x, (e x).fst = j x := by
    have eq : (fstHom L L L).toRingHom.comp e = j := by
      ext r
      · change (e (C r)).fst = _
        simp [e, c, j]
      · change (e X).fst = _
        simp [e, j]
    exact DFunLike.congr_fun eq
  obtain ⟨σ, hσ, hc⟩ := lift_dual j hj e he
  let D : Diff i := {
    toFun := fun x => (σ (i x)).snd
    map_add' := by intros; simp
    map_zero' := by simp
    prod := by
      intro x y
      change (σ (i (x * y))).snd = i x * (σ (i y)).snd + i y * (σ (i x)).snd
      rw [map_mul, map_mul, snd_mul, hσ, hσ, smul_eq_mul, op_smul_eq_mul, mul_comm _ (i y)] }
  have hC (r : R) : D (algebraMap R A r) = 0 := by
    have eq := congrArg TrivSqZeroExt.snd (hc (C r))
    change (σ (i (algebraMap R A r))).snd = 0
    simpa [j, e, c] using eq
  have hX : D a = 1 := by
    change (σ (i a)).snd = 1
    simpa [j, e] using congrArg TrivSqZeroExt.snd (hc X)
  exact zero_ne_one ((h D hC).symm.trans hX)

end KroneckerAlgebraic.NY
