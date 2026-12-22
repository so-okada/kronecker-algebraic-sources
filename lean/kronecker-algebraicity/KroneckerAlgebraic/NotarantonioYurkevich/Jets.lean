import KroneckerAlgebraic.NotarantonioYurkevich.Differentials
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.AdjoinRoot

/-!
# Derivations modulo a distinguished polynomial

Let `S` be a complete local ring and let `g = p v` be a Weierstrass
factorization in `S[[u]]`. For a homomorphism `i : S → L` and a derivation
`d` relative to `i`, lift the evaluation map to dual numbers over
`L[u]/(p.map i)`. Its second component extends `d` and kills `u`.
The lift factors through `g²`, so no continuity of `d` is required.

The construction uses mathlib's `PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient`.
It replaces the separate kernel roots in the project's 16 December 2026 proof plan, §3.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY
open Polynomial TrivSqZeroExt

variable {S L B : Type} [CommRing S] [CommRing L] [CommRing B]

def first (B : Type) [CommRing B] : TrivSqZeroExt B B →+* B :=
  (fstHom B B B).toRingHom

def second (σ : S →+* TrivSqZeroExt B B) : Diff ((first B).comp σ) where
  toFun x := (σ x).snd
  map_zero' := by simp
  map_add' := by intros; simp
  prod x y := by
    change (σ (x * y)).snd = (σ x).fst * (σ y).snd + (σ y).fst * (σ x).snd
    rw [map_mul, snd_mul, smul_eq_mul, op_smul_eq_mul, mul_comm _ (σ y).fst]

/-- The coefficient homomorphism `a ↦ c(i a) + ε c(d a)` with `ε² = 0`. -/
def dualCoeff {i : S →+* L} (d : Diff i) (c : L →+* B) :
    S →+* TrivSqZeroExt B B where
  toFun a := inl (c (i a)) + inr (c (d a))
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp
  map_one' := by
    have hd : d 1 = 0 := by simpa using (d.mul 1 1).symm
    ext <;> simp [hd]
  map_mul' a b := by
    ext <;> simp [d.mul, mul_comm]

/-- A polynomial homomorphism killing `p²` extends through the quotient by `g²`. -/
private theorem descend {p : S[X]} {g v : PowerSeries S} [IsLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (h : g.IsWeierstrassFactorization p v)
    (e : S[X] →+* B) (he : e p * e p = 0) :
    ∃ σ : PowerSeries S →+* B, ∀ r : S[X], σ ↑r = e r := by
  let I := Ideal.span {p * p}
  let J := Ideal.span {g * g}
  have hI : ∀ x ∈ I, e x = 0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_mul, he, zero_mul]
  let E := (h.mul h).algEquivQuotient
  let ψ := Ideal.Quotient.lift I e hI
  refine ⟨ψ.comp (E.symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk J)), ?_⟩
  intro r
  have eq : E (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J (r : PowerSeries S) := by
    simp [E, I, J, PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply,
      Polynomial.coeToPowerSeries.algHom_apply]
  change ψ (E.symm (Ideal.Quotient.mk J ↑r)) = e r
  rw [← eq, E.symm_apply_apply]
  exact Ideal.Quotient.lift_mk I e hI

/-- A first-order lift on all series with prescribed values on coefficients and `u`. -/
theorem exists_jet [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
    {i : S →+* L} (d : Diff i) {p : S[X]} {g v : PowerSeries S}
    (h : g.IsWeierstrassFactorization p v) :
    ∃ (φ : PowerSeries S →+* AdjoinRoot (p.map i)) (D : Diff φ),
      (∀ r : S[X], φ ↑r = AdjoinRoot.mk (p.map i) (r.map i)) ∧
      φ g = 0 ∧ (∀ a, D (PowerSeries.C a) = algebraMap L _ (d a)) ∧
      D PowerSeries.X = 0 := by
  let A := AdjoinRoot (p.map i)
  let c := algebraMap L A
  let q := AdjoinRoot.mk (p.map i)
  let e := eval₂RingHom (dualCoeff d c) (inl (q X))
  have hπ : (first A).comp e = q.comp (mapRingHom i) := by
    ext a
    · change (first A) (e (C a)) = q ((C a).map i)
      rw [show e (C a) = dualCoeff d c a by simp [e], map_C]
      change (inl (c (i a)) + inr (c (d a)) : TrivSqZeroExt A A).fst = _
      simp only [fst_add, fst_inl, fst_inr, add_zero]
      rfl
    · change (first A) (e X) = q (X.map i)
      rw [show e X = inl (q X) by simp [e], map_X]
      rfl
  have hf (r : S[X]) : (e r).fst = q (r.map i) := DFunLike.congr_fun hπ r
  have hp : e p * e p = 0 := by
    have h0 : (e p).fst = 0 := (hf p).trans AdjoinRoot.mk_self
    have h1 := inl_fst_add_inr_snd_eq (e p)
    rw [h0, inl_zero, zero_add] at h1
    exact h1 ▸ inr_mul_inr (R := A) (e p).snd (e p).snd
  obtain ⟨σ, hσ⟩ := descend h e hp
  have hφ (r : S[X]) : (first A).comp σ ↑r = q (r.map i) := by
    rw [RingHom.comp_apply, hσ]
    exact hf r
  refine ⟨_, second σ, hφ, ?_, ?_, ?_⟩
  · rw [h.eq_mul, map_mul, hφ]
    exact mul_eq_zero_of_left AdjoinRoot.mk_self _
  · intro a
    change (σ (PowerSeries.C a)).snd = _
    rw [← Polynomial.coe_C, hσ, show e (C a) = dualCoeff d c a by simp [e]]
    simp [dualCoeff, c]
    rfl
  · change (σ PowerSeries.X).snd = _
    rw [← Polynomial.coe_X, hσ, show e X = inl (q X) by simp [e]]
    rfl

end KroneckerAlgebraic.NY
