import KroneckerAlgebraic.NotarantonioYurkevich.Jets
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Separating the boundary derivatives without splitting the kernel

For `n` equations assume `A ≡ u I` and `B ≡ I` over the residue field.
Use Weierstrass preparation on `det A`. In the resulting quotient, the
adjugate kills the `A` term. Taking the coefficient of `u^(n-1)` in the
unique polynomial representatives of `adj A * B` gives a matrix reducing
to the identity. This argument allows multiple roots of the determinant.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY
open Polynomial Matrix

variable {S L : Type} [CommRing S] [IsLocalRing S]
  [IsAdicComplete (IsLocalRing.maximalIdeal S) S] [Field L]

/-- Extract one coefficient both before and after scalar extension. -/
private theorem extract {g v : PowerSeries S} {p : S[X]} {n k : ℕ} (hk : k < n)
    (hg : PowerSeries.map (IsLocalRing.residue S) g = PowerSeries.X ^ n)
    (h : g.IsWeierstrassFactorization p v)
    {i : S →+* L} {φ : PowerSeries S →+* AdjoinRoot (p.map i)}
    (hφ : ∀ r : S[X], φ ↑r = AdjoinRoot.mk (p.map i) (r.map i)) (h0 : φ g = 0)
    (f : PowerSeries S) :
    ∃ a : S, IsLocalRing.residue S a =
        PowerSeries.coeff k (PowerSeries.map (IsLocalRing.residue S) f) ∧
      (lcoeff L k) (AdjoinRoot.modByMonicHom (h.isDistinguishedAt.monic.map i) (φ f)) =
        i a := by
  obtain ⟨q, r, hr⟩ := f.exists_isWeierstrassDivision h.map_ne_zero
  refine ⟨r.coeff k, ?_, ?_⟩
  · rw [hr.eq_mul_add, map_add, map_mul, hg, map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (not_le.mpr hk), zero_add, PowerSeries.coeff_map, Polynomial.coeff_coe]
  · have hm := h.isDistinguishedAt.monic
    have hdeg : (r.map i).degree < (p.map i).degree := by
      rw [hm.degree_map, Polynomial.degree_eq_natDegree hm.ne_zero, h.natDegree_eq_toNat_order_map]
      exact lt_of_le_of_lt Polynomial.degree_map_le hr.degree_lt
    rw [hr.eq_mul_add, map_add, map_mul, h0, zero_mul, zero_add, hφ,
      AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (hm.map i)).mpr hdeg,
      lcoeff_apply, coeff_map]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Project a linear relation over an algebra to one over its scalar field. -/
private theorem project {R : Type} [CommRing R] [Algebra L R] (pick : R →ₗ[L] L)
    (N : Matrix ι ι R) (x : ι → L)
    (h : N *ᵥ (fun j => algebraMap L R (x j)) = 0) :
    (N.map pick) *ᵥ x = 0 := by
  funext j
  have he := congrArg pick (congrFun h j)
  simp only [mulVec, dotProduct, Pi.zero_apply, map_sum, map_zero, Matrix.map_apply] at he ⊢
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he
  rw [mul_comm (N j k), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The coefficient of degree `n - 1` detects relations among constant vectors. -/
private theorem separate [Nonempty ι] (M : Matrix ι ι (PowerSeries S))
    (hM : (PowerSeries.map (IsLocalRing.residue S)).mapMatrix M =
      (PowerSeries.X (R := IsLocalRing.ResidueField S)) ^ (Fintype.card ι - 1) •
        (1 : Matrix ι ι (PowerSeries (IsLocalRing.ResidueField S))))
    {g v : PowerSeries S} {p : S[X]}
    (hg : PowerSeries.map (IsLocalRing.residue S) g = PowerSeries.X ^ Fintype.card ι)
    (h : g.IsWeierstrassFactorization p v)
    {i : S →+* L} (hi : Function.Injective i) {φ : PowerSeries S →+* AdjoinRoot (p.map i)}
    (hφ : ∀ r : S[X], φ ↑r = AdjoinRoot.mk (p.map i) (r.map i)) (h0 : φ g = 0)
    (x : ι → L) (hx : φ.mapMatrix M *ᵥ (fun j => algebraMap L _ (x j)) = 0) : x = 0 := by
  let k := Fintype.card ι - 1
  have hk : k < Fintype.card ι := Nat.sub_lt Fintype.card_pos (by decide)
  let pick := (lcoeff L k).comp (AdjoinRoot.modByMonicHom (h.isDistinguishedAt.monic.map i))
  choose a ha hb using fun j l => extract hk hg h hφ h0 (M j l)
  let T : Matrix ι ι S := Matrix.of a
  have ht : (IsLocalRing.residue S).mapMatrix T = 1 := by
    ext j l
    change IsLocalRing.residue S (a j l) = _
    rw [ha]
    change PowerSeries.coeff k (((PowerSeries.map (IsLocalRing.residue S)).mapMatrix M) j l) = _
    rw [hM, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
    split <;> simp [k, PowerSeries.coeff_X_pow]
  have hn : T.det ≠ 0 := by
    intro he
    have := congrArg (IsLocalRing.residue S) he
    rw [RingHom.map_det, ht, det_one, map_zero] at this
    exact one_ne_zero this
  have hd : (i.mapMatrix T).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff i hi).mpr hn
  have ht' : i.mapMatrix T = (φ.mapMatrix M).map pick := by
    ext j l
    exact (hb j l).symm
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  rw [ht']
  exact project pick _ _ hx

/-- If every relative derivation satisfies the linearized equations, all
boundary derivatives vanish. Only an injective coefficient embedding is needed. -/
theorem boundary_zero [Nonempty ι] (A B : Matrix ι ι (PowerSeries S))
    (hA : (PowerSeries.map (IsLocalRing.residue S)).mapMatrix A =
      (PowerSeries.X (R := IsLocalRing.ResidueField S)) •
        (1 : Matrix ι ι (PowerSeries (IsLocalRing.ResidueField S))))
    (hB : (PowerSeries.map (IsLocalRing.residue S)).mapMatrix B = 1)
    {i : S →+* L} (hi : Function.Injective i) (d : Diff i) (z : ι → S)
    (h : ∀ (R : Type) [CommRing R] (j : L →+* R) (φ : PowerSeries S →+* R) (D : Diff φ),
      (∀ a, D (PowerSeries.C a) = j (d a)) → D PowerSeries.X = 0 →
        ∃ w : ι → R, φ.mapMatrix A *ᵥ w +
          φ.mapMatrix B *ᵥ (fun l => j (d (z l))) = 0) :
    (fun l => d (z l)) = 0 := by
  have hg : PowerSeries.map (IsLocalRing.residue S) A.det = PowerSeries.X ^ Fintype.card ι := by
    rw [RingHom.map_det, hA, Matrix.det_smul, det_one, mul_one]
  have hg0 : PowerSeries.map (IsLocalRing.residue S) A.det ≠ 0 :=
    hg.symm ▸ pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨p, v, hv⟩ := PowerSeries.exists_isWeierstrassFactorization hg0
  obtain ⟨φ, D, hφ, h0, hC, hX⟩ := exists_jet d hv
  obtain ⟨w, hw⟩ := h _ (algebraMap L _) φ D hC hX
  apply separate (A.adjugate * B) _ hg hv hi hφ h0
  · have he := congrArg ((φ.mapMatrix A).adjugate.mulVec) hw
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, ← RingHom.map_det,
      h0, zero_smul, Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at he
    rw [map_mul, RingHom.map_adjugate]
    exact he
  · rw [map_mul, RingHom.map_adjugate, hA, hB, Matrix.adjugate_smul,
      Matrix.adjugate_one, Matrix.mul_one]

end KroneckerAlgebraic.NY
