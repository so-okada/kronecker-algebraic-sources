import KroneckerRWInput
import KroneckerCanonicalTitsNecessary
import KroneckerEmptySingularEuler

/-! Unconditional RW comparison when the Kronecker Tits value exceeds one.
The integer remainder in each partition variance is essential. A real
Cauchy–Schwarz bound alone only gives a threshold of m. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace TorusLocalization
open KroneckerFiniteEnumerationSourceSplit KroneckerFiniteQuiverHom
open KroneckerScopedModuli KroneckerOrdinarySingularEuler
attribute [local instance] Classical.decEq Classical.propDecidable

variable {m a b : ℕ}

def squareSum (P : OrderedPartition m a) : ℕ := ∑ i, (P.val i).val * (P.val i).val

theorem variance_remainder (P : OrderedPartition m a) :
    (a : ℤ)^2 + (↑(a % m) : ℤ) * (m - (↑(a % m) : ℤ)) ≤ (m : ℤ) * squareSum P := by
  let q : ℤ := ↑(a / m)
  let x (i : Fin m) : ℤ := (P.val i).val
  have h (i : Fin m) : 0 ≤ x i * x i - (2*q+1) * x i + (q*q+q) := by
    rcases le_or_gt (x i) q with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ q+1-x i by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ x i-q by omega) (show 0 ≤ x i-(q+1) by omega)]
  have hx : ∑ i, x i = (a : ℤ) := by
    unfold x
    exact_mod_cast P.property
  have hs : ∑ i, x i * x i = (squareSum P : ℤ) := by simp [squareSum,x]
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, ← Finset.mul_sum,
      hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have he : (↑(a % m) : ℤ) = (a : ℤ) - m*q := by
    apply eq_sub_of_add_eq
    unfold q
    exact_mod_cast Nat.mod_add_div a m
  rw [he]
  nlinarith only [mul_nonneg (Int.natCast_nonneg m) hh]

theorem variance (P : OrderedPartition m a) (hm : 0 < m) :
    (a : ℤ)^2 ≤ (m : ℤ) * squareSum P ∧
    (¬m ∣ a → (a : ℤ)^2 + m - 1 ≤ (m : ℤ) * squareSum P) := by
  have h := variance_remainder P
  have lt := Nat.mod_lt a hm
  have hn : 0 ≤ (↑(a % m) : ℤ) := by omega
  have hl : 0 ≤ (m : ℤ) - (↑(a % m) : ℤ) := by omega
  refine ⟨by linarith only [h, mul_nonneg hn hl], ?_⟩
  intro hnd
  have hz : a % m ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnd
  have h₁ : 0 ≤ (↑(a % m) : ℤ) - 1 := by omega
  have h₂ : 0 ≤ (m : ℤ) - (↑(a % m) : ℤ) - 1 := by omega
  nlinarith only [h, mul_nonneg h₁ h₂]

theorem projected_tits (P : OrderedPartition m a) (Q : OrderedPartition m b)
    (hm : 0 < m) (hs : squareSum P + squareSum Q ≤ a*b+1) :
    (b : ℤ)^2 + (a : ℤ)^2 - (m : ℤ)*b*a ≤ 1 := by
  have ht : (squareSum P : ℤ) + squareSum Q ≤ (a : ℤ)*b+1 := by exact_mod_cast hs
  have hm' := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg m)
  obtain ⟨hp,hp'⟩ := variance P hm
  obtain ⟨hq,hq'⟩ := variance Q hm
  by_cases ha : m ∣ a
  · by_cases hb : m ∣ b
    · have hd : ((m : ℤ)^2) ∣ (b : ℤ)^2 + (a : ℤ)^2 - (m : ℤ)*b*a := by
        have ha' : (m : ℤ) ∣ a := by exact_mod_cast ha
        have hb' : (m : ℤ) ∣ b := by exact_mod_cast hb
        refine dvd_sub (dvd_add (pow_dvd_pow_of_dvd hb' 2) (pow_dvd_pow_of_dvd ha' 2)) ?_
        rw [pow_two]
        exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) hb') _
      obtain ⟨z,hz⟩ := hd
      have hle : (b : ℤ)^2 + (a : ℤ)^2 - (m : ℤ)*b*a ≤ m := by nlinarith only [hp,hq,hm']
      by_cases h : m = 1
      · omega
      by_cases hz' : z ≤ 0
      · exact le_trans (hz.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz')) zero_le_one
      have h2 : (2 : ℤ) ≤ m := by omega
      have hz1 : 1 ≤ z := by omega
      nlinarith only [hz, hle, h2, mul_le_mul_of_nonneg_left hz1 (sq_nonneg (m : ℤ))]
    · nlinarith only [hp,hq' hb,hm']
  · nlinarith only [hp' ha,hq,hm']

theorem bipartite_bound (P : OrderedPartition m a) (Q : OrderedPartition m b)
    (ha : 0 < a) (hn : Nonempty (canonical (bipartiteDatum P Q))) :
    squareSum P + squareSum Q ≤ a*b+1 := by
  obtain ⟨R,hR⟩ := (KroneckerCanonicalStableOrbit.space_nonempty_iff
    (bipartiteDatum P Q).source (bipartiteDatum P Q).target
    (bipartiteDatum P Q).dimension (bipartiteDatum P Q).weight).mp hn
  have hv : ∃ v, 0 < (bipartiteDatum P Q).dimension v := by
    by_contra! h
    have hp (i : Fin m) : (P.val i).val = 0 := Nat.eq_zero_of_le_zero (h (.inl i))
    have hx := P.property
    simp only [hp, Finset.sum_const_zero] at hx
    omega
  have ht := stable_euler_le_one hR hv
  change (∑ v : Fin m ⊕ Fin m, _ ) ≤ (∑ e : Fin m × Fin m, _ ) + 1 at ht
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at ht
  change squareSum P + squareSum Q ≤
    (∑ i, ∑ j, (Q.val j).val * (P.val i).val) + 1 at ht
  simp only [← Finset.sum_mul, Q.property, ← Finset.mul_sum, P.property] at ht
  rwa [Nat.mul_comm b a] at ht

theorem rw_outside_roots (G : Geometry) (m a b : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (ht : 1 < (b : ℤ)^2 + (a : ℤ)^2 - (m : ℤ)*b*a) :
    bipartiteSum m a b = (m : ℤ) * G.euler (KroneckerAllMPublishedDatum.datum m b a) := by
  have he (P : OrderedPartition m a) (Q : OrderedPartition m b) : bipartiteEuler P Q = 0 := by
    let : IsEmpty (canonical (bipartiteDatum P Q)) :=
      ⟨fun x => ht.not_ge (projected_tits P Q hm (bipartite_bound P Q ha ⟨x⟩))⟩
    exact ordinaryEuler_empty _
  let : IsEmpty (canonical (KroneckerAllMPublishedDatum.datum m b a)) :=
    ⟨fun x => ht.not_ge (KroneckerCanonicalTitsNecessary.tits_le_one m b a hb ⟨x⟩)⟩
  rw [← G.euler_comparison, show ordinaryEuler _ (G.canonicalAdmissible
    (KroneckerAllMPublishedDatum.datum m b a)) = 0 from ordinaryEuler_empty _]
  simp [bipartiteSum,he]

end TorusLocalization
