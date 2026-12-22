import KroneckerBLMMRFlagRelative
import KroneckerOrdinarySingularEuler

/-!
# Relative rank identities from exact sequences

The two pairs share a sequence of rational vector spaces in the relative
positions. The absolute terms are their ordinary singular homology. We
assume the maps and exactness, including surjectivity in degree zero.
Rank-nullity then determines the correction terms for each pair.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler
open Module

/-- Exactness at the three types of terms in a homology sequence.
The connecting map indexed by n has domain R (n+1). -/
def PairExact (X A : TopCat.{0}) (R : ℕ → ModuleCat.{0} ℚ) : Prop :=
  ∃ (i : ∀ n : ℕ, Homology A n →ₗ[ℚ] Homology X n)
    (j : ∀ n : ℕ, Homology X n →ₗ[ℚ] R n)
    (δ : ∀ n : ℕ, R (n+1) →ₗ[ℚ] Homology A n),
    (∀ n, LinearMap.range (i n) = LinearMap.ker (j n)) ∧
    (∀ n, LinearMap.range (j (n+1)) = LinearMap.ker (δ n)) ∧
    (∀ n, LinearMap.range (δ n) = LinearMap.ker (i n)) ∧
    Function.Surjective (j 0)

/-- The relative terms agree for the two pairs. The maps may differ. -/
def CommonExact (X Y A B : TopCat.{0}) : Prop :=
  ∃ R : ℕ → ModuleCat.{0} ℚ, (∀ n, FiniteDimensional ℚ (R n)) ∧
    (Function.support (fun n => finrank ℚ (R n))).Finite ∧
    PairExact X A R ∧ PairExact Y B R

theorem PairExact.ranks {X A : TopCat.{0}} {R : ℕ → ModuleCat.{0} ℚ}
    (h : PairExact X A R) (hx : Admissible X) (ha : Admissible A)
    (hR : ∀ n, FiniteDimensional ℚ (R n))
    (hs : (Function.support (fun n => finrank ℚ (R n))).Finite) :
    ∃ p : ℕ → ℕ, (Function.support p).Finite ∧ p 0 = 0 ∧
      ∀ n, (betti X n : ℤ) - betti A n = (finrank ℚ (R n) : ℤ) - p n - p (n+1) := by
  obtain ⟨i, j, δ, hij, hjδ, hδi, h₀⟩ := h
  let p : ℕ → ℕ := fun
    | 0 => 0
    | n+1 => finrank ℚ (LinearMap.range (δ n))
  have hr (n : ℕ) :
      p n + finrank ℚ (LinearMap.range (j n)) = finrank ℚ (R n) := by
    cases n with
    | zero =>
      change 0 + finrank ℚ (LinearMap.range (j 0)) = finrank ℚ (R 0)
      rw [zero_add, LinearMap.range_eq_top.mpr h₀, finrank_top]
    | succ n =>
      let : FiniteDimensional ℚ (R (n+1)) := hR _
      have he := (δ n).finrank_range_add_finrank_ker
      rw [← hjδ n] at he
      exact he
  refine ⟨p, ?_, rfl, ?_⟩
  · apply hs.subset
    intro n hn
    change p n ≠ 0 at hn
    change finrank ℚ (R n) ≠ 0
    have he := hr n
    omega
  · intro n
    let : FiniteDimensional ℚ (Homology A n) := ha.1 n
    let : FiniteDimensional ℚ (Homology X n) := hx.1 n
    have hi := (i n).finrank_range_add_finrank_ker
    have hj := (j n).finrank_range_add_finrank_ker
    rw [← hδi n] at hi
    rw [← hij n] at hj
    change finrank ℚ (LinearMap.range (i n)) + p (n+1) = betti A n at hi
    change finrank ℚ (LinearMap.range (j n)) + finrank ℚ (LinearMap.range (i n)) =
      betti X n at hj
    have he := hr n
    omega

theorem common_ranks_of_exact {X Y A B : TopCat.{0}}
    (hx : Admissible X) (hy : Admissible Y) (ha : Admissible A) (hb : Admissible B)
    (h : CommonExact X Y A B) : CommonRelativeRanks X Y A B := by
  obtain ⟨R, hR, hs, hXA, hYB⟩ := h
  obtain ⟨p, hp, hp₀, hp'⟩ := hXA.ranks hx ha hR hs
  obtain ⟨q, hq, hq₀, hq'⟩ := hYB.ranks hy hb hR hs
  exact ⟨fun n => finrank ℚ (R n), p, q, hp, hq, hp₀, hq₀, hp', hq'⟩

end BLMMRPrimitive.Flags
