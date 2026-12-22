import KroneckerBLMMREnumerationCriterion

/-!
# A finite criterion at any fixed lower bound for the quadratic form

The test uses only the sorting and reflection region. A bound on the norm
loss bounds the two independent offsets from (2,3). The original set of
dimension vectors in the same norm range can be infinite.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerCitedGeometry

def normCases (m k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k.sqrt+3)) ×ˢ (Finset.range (2*k.sqrt+4))).filter
    (fun p => 2 ≤ p.1 ∧ p.1 < p.2 ∧ p.1.Coprime p.2 ∧ 2*p.2 ≤ m*p.1 ∧
      13 - 6*(m : ℤ) - k ≤ normValue m p.1 p.2)

private theorem offset_bound (x n k : ℕ) (h : n ≤ x)
    (hq : ((x : ℤ) - n)^2 ≤ (k : ℤ)) : x ≤ n + k.sqrt := by
  have he : ((x-n : ℕ) : ℤ)^2 ≤ (k : ℤ) := by rw [Nat.cast_sub h]; exact hq
  have hn : (x-n)^2 ≤ k := by exact_mod_cast he
  rw [pow_two] at hn
  have hs := Nat.le_sqrt.mpr hn
  omega

theorem mem_normCases {m k a b : ℕ} (hm : 3 ≤ m) :
    (a,b) ∈ normCases m k ↔ 2 ≤ a ∧ a < b ∧ a.Coprime b ∧ 2*b ≤ m*a ∧
      13 - 6*(m : ℤ) - k ≤ normValue m a b := by
  rw [normCases, Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨ha,hb,hc,hd,hq⟩ := h
  have hg := norm_core_gap hm ha hb.le hc hd
  have ha' := offset_bound a 2 k ha (by
    push_cast
    linarith only [hg,hq,sq_nonneg ((b : ℤ)-a-1)])
  have hb' := offset_bound b (a+1) k hb (by
    push_cast
    linarith only [hg,hq,sq_nonneg ((a : ℤ)-2)])
  rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
  omega

def ExactAt (m a b : ℕ) : Prop :=
  PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (topEuler m a b : ℚ)

theorem finite_norm_criterion {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      13 - 6*(m : ℤ) - k ≤ normValue m a b → ExactAt m a b) ↔
    ∀ p ∈ normCases m k, ExactAt m p.1 p.2 := by
  constructor
  · rintro h ⟨a,b⟩ hp
    obtain ⟨ha,hb,hc,_,hq⟩ := (mem_normCases hm).mp hp
    exact h a b (by omega) (by omega) hc hq
  · intro h a b ha hb hc hq
    apply (compared_iff_canonical geometry m a b).mp
    refine compared_of_core geometry hm (fun q => 13 - 6*(m : ℤ) - k ≤ q) ?_ a b ha hb hc hq
    intro u v hu hv hc' hd hq'
    exact (compared_iff_canonical geometry m u v).mpr
      (h (u,v) ((mem_normCases hm).mpr ⟨hu,hv,hc',hd,hq'⟩))

end BLMMRPrimitive
