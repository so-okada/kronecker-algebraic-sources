import KroneckerRWDiagonalAction
import KroneckerRWGradingDimensions
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Detection by a finite cyclic group. A cut in the cyclic spectrum with
a gap on both sides gives an integer grading without any wraparound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerFiniteQuiverHom Module KroneckerPublishedModuli KroneckerCanonicalStableOrbit
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Covariant
variable {V A : Type} {s t : A → V} {d : V → ℕ}
  {R : Representation s t d} {w : A → ℤ} {q : ℂ} (F : Covariant R w q)

def eigenSet (v : V) : Finset ℂ :=
  (WellFoundedGT.finite_ne_bot_of_iSupIndep (F.op v).independent_maxGenEigenspace).toFinset

theorem eigen_mem (v : V) (z : ℂ) :
    z ∈ F.eigenSet v ↔ (F.op v).maxGenEigenspace z ≠ ⊥ := by
  simp [eigenSet]

theorem eigen_bound (v : V) : (F.eigenSet v).card ≤ d v := by
  let U := fun z : ↥(F.eigenSet v) => (F.op v).maxGenEigenspace z.val
  have hi : iSupIndep U :=
    (F.op v).independent_maxGenEigenspace.comp (f := Subtype.val) Subtype.val_injective
  have ht : (⨆ i, U i) = ⊤ := by
    apply top_unique
    rw [← (F.op v).iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun z => ?_
    by_cases h : (F.op v).maxGenEigenspace z = ⊥
    · rw [h]
      exact bot_le
    exact le_iSup U ⟨z,(F.eigen_mem v z).mpr h⟩
  have h : DirectSum.IsInternal U :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h).finrank_eq
  rw [Module.finrank_directSum] at he
  have hle : ∑ _i : ↥(F.eigenSet v), 1 ≤ ∑ i, finrank ℂ (U i) :=
    Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr (fun h0 =>
      (F.eigen_mem v _).mp i.property (Submodule.finrank_eq_zero.mp h0))
  rw [he] at hle
  simpa [Space, Module.finrank_pi] using hle

variable [Fintype V] {p : ℕ}

theorem cut (hp : IsPrimitiveRoot q p) (W : ℕ)
    (hlarge : (∑ v, d v) * (Finset.Icc (-(W : ℤ)) W).card < p)
    {μ : ℂ} (hn : μ ≠ 0) :
    ∃ ν ∈ spectrumOrbit q μ, ν ≠ 0 ∧ ∀ (v : V) (i : ℤ), -(W : ℤ) ≤ i → i ≤ W →
      (F.op v).maxGenEigenspace (q ^ i * ν) = ⊥ := by
  let B := Finset.Icc (-(W : ℤ)) W
  let S := Finset.univ.biUnion F.eigenSet
  have hs : S.card ≤ ∑ v, d v :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => F.eigen_bound v)
  let T := (S ×ˢ B).image (fun z => q ^ (-z.2) * z.1)
  have ht : T.card < p := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_product]
    exact (Nat.mul_le_mul_right B.card hs).trans_lt hlarge
  let g := fun i : Fin p => q ^ i.val * μ
  have hi : Function.Injective g := by
    intro i j e
    exact Fin.ext (hp.pow_inj i.isLt j.isLt (mul_right_cancel₀ hn e))
  obtain ⟨i,hi'⟩ : ∃ i : Fin p, g i ∉ T := by
    by_contra! hall
    have hc := Finset.card_le_card (show Finset.univ.image g ⊆ T from
      Finset.image_subset_iff.mpr fun i _ => hall i)
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at hc
    exact ht.not_ge hc
  have hq := hp.ne_zero (Nat.ne_zero_of_lt hlarge)
  refine ⟨g i, ⟨(i.val : ℤ), by simp [g]⟩, mul_ne_zero (pow_ne_zero _ hq) hn, ?_⟩
  intro v j hj hj'
  by_contra h
  have he : q ^ j * g i ∈ S := Finset.mem_biUnion.mpr
    ⟨v,Finset.mem_univ _,(F.eigen_mem v _).mpr h⟩
  apply hi'
  exact Finset.mem_image.mpr ⟨(q ^ j * g i,j),
    Finset.mem_product.mpr ⟨he,Finset.mem_Icc.mpr ⟨hj,hj'⟩⟩, by
      change q ^ (-j) * (q ^ j * g i) = g i
      rw [zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hq)]⟩

theorem cyclic_grading {θ : V → ℤ} (hR : Stable θ R) (hd : ∃ v, 0 < d v)
    (hp : IsPrimitiveRoot q p) (W : ℕ) (hw : ∀ e, -(W : ℤ) ≤ w e ∧ w e ≤ W)
    (hlarge : (∑ v, d v) * (Finset.Icc (-(W : ℤ)) W).card < p)
    (F : Covariant R w q) : Nonempty (Grading R w) := by
  have hq := hp.ne_zero (Nat.ne_zero_of_lt hlarge)
  obtain ⟨u,hu⟩ := hd
  let : Nonempty (Fin (d u)) := ⟨⟨0,hu⟩⟩
  obtain ⟨μ,hμ⟩ := End.exists_eigenvalue (F.op u)
  obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
  have hn : μ ≠ 0 := by
    intro hz
    have he := hx.apply_eq_smul
    rw [hz, zero_smul] at he
    exact hx.2 ((F.g u).injective (he.trans (map_zero (F.g u)).symm))
  obtain ⟨ν,⟨j,hj⟩,hv,hgap⟩ := F.cut hp W hlarge hn
  change q ^ j * μ = ν at hj
  have hm : μ ∈ spectrumOrbit q ν := by
    refine ⟨-j, ?_⟩
    change q ^ (-j) * ν = μ
    rw [← hj, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hq)]
  have htop := F.block_top hR (spectrumOrbit q ν) (fun e => orbit_closed hq ν (w e))
    (F.block_mem hm u (End.eigenspace_le_maxGenEigenspace hx.1)) hx.2
  let I := Set.Ico (0 : ℤ) (p : ℤ)
  let U := fun v n => if n ∈ I then (F.op v).maxGenEigenspace (q ^ n * ν) else ⊥
  have inj : Set.InjOn (fun n : ℤ => q ^ n * ν) I := by
    intro n a k b h
    change 0 ≤ n ∧ n < p at a
    change 0 ≤ k ∧ k < p at b
    have he : q ^ n.toNat = q ^ k.toNat := by
      rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg a.1, Int.toNat_of_nonneg b.1]
      exact mul_right_cancel₀ hv h
    have := hp.pow_inj (by omega : n.toNat < p) (by omega : k.toNat < p) he
    omega
  refine ⟨⟨U, ?_, ?_, ?_⟩⟩
  · intro v n
    by_cases a : n ∈ I
    · rw [show U v n = _ from ite_eq_left a]
      apply ((F.op v).independent_maxGenEigenspace (q ^ n * ν)).mono_right
      refine iSup₂_le fun k h => ?_
      by_cases b : k ∈ I
      · simp only [U,ite_eq_left b]
        exact le_iSup₂_of_le (q ^ k * ν) (fun he => h (inj b a he)) le_rfl
      · simp [U,b]
    · simp [U,a]
  · intro v
    apply top_unique
    rw [← htop v]
    refine iSup₂_le ?_
    rintro _ ⟨n,rfl⟩
    have hpos : (0 : ℤ) < p := by omega
    have hmod : n % (p : ℤ) ∈ I := ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    refine le_trans ?_ (le_iSup (U v) (n % (p : ℤ)))
    have e : q ^ (n % (p : ℤ)) = q ^ n := by
      rw [Int.emod_def, zpow_sub₀ hq, zpow_mul, hp.zpow_eq_one, one_zpow, div_one]
    simp only [U,ite_eq_left hmod,e,le_refl]
  · intro e n y hy
    by_cases a : n ∈ I
    · simp only [U,ite_eq_left a] at hy
      by_cases b : n + w e ∈ I
      · simp only [U,ite_eq_left b]
        rw [add_comm, zpow_add₀ hq, mul_assoc]
        exact F.generalized e _ y hy
      have hbot : (F.op (s e)).maxGenEigenspace (q ^ n * ν) = ⊥ := by
        change 0 ≤ n ∧ n < p at a
        change ¬(0 ≤ n + w e ∧ n + w e < p) at b
        have ha := hw e
        by_cases h : n ≤ W
        · exact hgap _ _ (by omega) h
        have hh := hgap (s e) (n-p) (by omega) (by omega)
        rwa [zpow_sub₀ hq, hp.zpow_eq_one, div_one] at hh
      rw [hbot, Submodule.mem_bot] at hy
      rw [hy,map_zero]
      exact Submodule.zero_mem _
    · simp [U,a] at hy
      rw [hy,map_zero]
      exact Submodule.zero_mem _

end Covariant

def detectionBound (D : Datum) (w : D.A → ℤ) : ℕ :=
  let W := Finset.univ.sup fun e => (w e).natAbs
  (∑ v, D.dimension v) * (Finset.Icc (-(W : ℤ)) W).card

theorem fixed_eq_primitive (D : Datum) (w : D.A → ℤ)
    (hd : ∃ v, 0 < D.dimension v) {p : ℕ} {q : ℂˣ} (hp : IsPrimitiveRoot q.val p)
    (hl : detectionBound D w < p) :
    fixed D w = {x | act D w q x = x} := by
  ext x
  refine ⟨fun h => h q, ?_⟩
  intro h
  obtain ⟨M,rfl⟩ := project_surjective D.source D.target D.dimension D.weight x
  obtain ⟨F⟩ := covariant_of_act_eq D w M q h
  apply (fixed_iff_graded D w M hd).mpr
  refine Covariant.cyclic_grading M.property hd hp
    (Finset.univ.sup fun e => (w e).natAbs) ?_ hl F
  intro e
  have hle := Finset.le_sup (f := fun a => (w a).natAbs) (Finset.mem_univ e)
  omega

end TorusLocalization
