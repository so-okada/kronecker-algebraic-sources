import KroneckerWeistAdjacentKernel

/-! Interior terms in the two blocks of a Sylvester determinant. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries Finset

def middle {m : ℕ} (a b : Fin m → Bal) : Bal :=
  (∏ i, (a i + b i)) - (∏ i, a i) - ∏ i, b i

def properSets (m : ℕ) := ((univ : Finset (Fin m)).powerset.erase univ).erase ∅

theorem proper_card {m : ℕ} {s : Finset (Fin m)} (hs : s ∈ properSets m) :
    0 < s.card ∧ s.card < m := by
  simp only [properSets, mem_erase] at hs
  exact ⟨card_pos.mpr (ne_empty_iff_nonempty.mp hs.1),
    by simpa using card_lt_card (ssubset_univ_iff.mpr hs.2.1)⟩

theorem middle_expansion {m : ℕ} (hm : 0 < m) (u v : Bal) (a b : Fin m → Time) :
    middle (fun i => u*C (a i)) (fun i => v*C (b i)) =
      ∑ s ∈ properSets m, C ((∏ i ∈ s, a i)*(∏ i ∈ univ \ s, b i)) *
        (u^s.card*v^(m-s.card)) := by
  let f := fun s : Finset (Fin m) =>
    (∏ i ∈ s, u*C (a i))*(∏ i ∈ univ \ s, v*C (b i))
  let U := (univ : Finset (Fin m)).powerset
  have hu : (univ : Finset (Fin m)) ∈ U := mem_powerset.mpr (Subset.refl _)
  have hz : (∅ : Finset (Fin m)) ∈ U.erase univ := by
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr (empty_subset _)⟩
    intro h
    have hx := mem_univ (⟨0,hm⟩ : Fin m)
    rw [← h] at hx
    exact notMem_empty _ hx
  have hu' := sum_erase_add _ f hu
  have hz' := sum_erase_add _ f hz
  unfold middle
  rw [prod_add]
  change (∑ s ∈ U, f s) - _ - _ = _
  rw [← hu', ← hz']
  have e₁ : f univ = ∏ i, u*C (a i) := by simp [f]
  have e₂ : f ∅ = ∏ i, v*C (b i) := by simp [f]
  rw [e₁,e₂,add_sub_cancel_right,add_sub_cancel_right]
  refine sum_congr rfl ?_
  intro s _
  dsimp only [f]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,map_mul,map_prod,map_prod]
  ring

theorem cross_middle (d : ℕ) (p : Bal) (a b c e : Fin (d+1) → Time) :
    Cross d p (middle (fun i => X*C (a i)) (fun i => 1*C (b i)) *
      middle (fun i => X^d*C (c i)) (fun i => p*C (e i))) := by
  rw [middle_expansion (by omega), middle_expansion (by omega), sum_mul]
  apply Cross.sum
  intro s hs
  rw [mul_sum]
  apply Cross.sum
  intro u hu
  have hs' := proper_card hs
  have hu' := proper_card hu
  have H := cross_monomial (p:=p) (d:=d) s.card (d+1-u.card)
    (by omega) (by omega) (by omega) (by omega)
  rw [show d+1-(d+1-u.card) = u.card by omega] at H
  rw [one_pow, mul_one, mul_mul_mul_comm, ← mul_assoc (X^s.card), ← map_mul]
  exact H.scale _

end WeistAdjacent
