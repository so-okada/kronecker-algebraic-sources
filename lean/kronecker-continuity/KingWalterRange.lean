import KingWalterEuler
import KingWalterCharts
import KroneckerFundamentalEulerReduction
import KroneckerNullRootExclusion

/-! Reflection extends the scalar calculation to the entire first negative Tits value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerAllMPublishedDatum KroneckerNegativeTitsSymmetry
open KroneckerOrdinarySingularEuler KroneckerCanonicalKroneckerModuli

def actualGeometry : Geometry where
  space := canonical
  presentation D _ := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  admissible D _ := canonical_finite D

theorem first_pair (m c d : ℕ) (hm : 3 ≤ m) (hc : 0 < c) (hcd : c ≤ d)
    (hd : 2*d ≤ m*c) (hq : 2 - (m : ℤ) ≤ tits m c d) : c = 1 ∧ d = 1 := by
  unfold tits at hq
  have h1 : (1 : ℤ) ≤ c := by omega
  have h2 : (0 : ℤ) ≤ (d : ℤ) - c := by omega
  have h3 : 2 * (d : ℤ) ≤ (m : ℤ) * c := by exact_mod_cast hd
  have h4 : (0 : ℤ) ≤ (c : ℤ)^2 - 1 := by nlinarith
  have h5 := mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) - 3 by omega) h4
  have h6 := mul_nonneg h2 (sub_nonneg.mpr h3)
  have he : (c : ℤ)^2 - 1 + ((d : ℤ) - c)^2 ≤ 0 := by nlinarith
  have he' : (c : ℤ) = 1 := by nlinarith [sq_nonneg ((d : ℤ) - c)]
  have he'' : (d : ℤ) = 1 := by nlinarith
  omega

theorem first_negative_euler (G : Geometry) (m a b : ℕ) (hm : 3 ≤ m)
    (hq : 2 - (m : ℤ) ≤ tits m a b) (hn : tits m a b < 0) :
    G.euler (datum m a b) = m := by
  obtain ⟨c, d, hc, hcd, hd, ⟨e⟩⟩ :=
    KroneckerFundamentalGeometricReduction.exists_reduction m a b hn
  obtain ⟨rfl, rfl⟩ := first_pair m c d hm hc hcd hd (e.tits_eq.symm ▸ hq)
  rw [← euler_eq, ← euler_one_one G m, ← euler_eq]
  exact KroneckerHomologyHomeomorphism.euler_eq (X := space m a b) (Y := space m 1 1)
    e.homeomorph _ _

theorem first_negative_canonical (m a b : ℕ) (hm : 3 ≤ m) (hq : tits m a b = 2 - (m : ℤ)) :
    canonicalEuler (datum m a b) = m :=
  first_negative_euler actualGeometry m a b hm hq.ge (by omega)

theorem equal_indivisible (m a : ℕ) (ha : 0 < a) (hi : Indivisible (datum m a a)) :
    a = 1 := by
  let e : Fin 2 → ℕ := fun _ => 1
  have hle : e ≤ (datum m a a).dimension := by
    intro v
    simpa [e, datum, dimension] using (show 1 ≤ a by omega)
  have hw : (∑ v, (datum m a a).weight v * (e v : ℤ)) = 0 := by
    change (∑ v : Fin 2, character a a v * (e v : ℤ)) = 0
    simp [character, e, Fin.sum_univ_two]
  rcases hi e hle hw with h | h
  · have h0 : (1 : ℕ) = 0 := congrFun h 0
    omega
  · exact (congrFun h 0).symm

/-- All nonempty weight-indivisible Kronecker moduli through dimension m − 1.
The real-root range and the two-arrow isotropic case are included. -/
theorem positive_through_first_range (G : Geometry) (m a b : ℕ)
    (hz : Nonzero (datum m a b)) (hi : Indivisible (datum m a b))
    (hn : Nonempty (G.space (datum m a b))) (hq : 2 - (m : ℤ) ≤ tits m a b) :
    1 ≤ G.euler (datum m a b) := by
  by_cases hp : 0 < tits m a b
  · have he : m*(a*b) < a*a + b*b := by
      unfold tits at hp
      have he' : (m : ℤ)*(a*b) < a*a + b*b := by nlinarith
      exact_mod_cast he'
    apply le_of_eq
    symm
    apply rigid_euler_one G _ hn
    change (∑ _i : Fin m, a * b) < ∑ v : Fin 2, dimension a b v * dimension a b v
    simpa [dimension, Fin.sum_univ_two] using he
  have hne := (nonzero_iff m a b).mp hz
  by_cases hm : 3 ≤ m
  · have ht : tits m a b < 0 := by
      refine lt_of_le_of_ne (le_of_not_gt hp) ?_
      intro h
      obtain ⟨ha, hb⟩ := KroneckerNullRootExclusion.zero m hm a b h
      omega
    rw [first_negative_euler G m a b hm hq ht]
    omega
  have hm2 : m = 2 := by omega
  subst m
  have hab : a = b := by
    unfold tits at hp
    push Not at hp
    norm_num at hp
    have : (a : ℤ) = b := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    omega
  subst b
  have ha := equal_indivisible 2 a (by omega) hi
  subst a
  exact positive_one_one G 2 hn

end KingWalterExperiment
