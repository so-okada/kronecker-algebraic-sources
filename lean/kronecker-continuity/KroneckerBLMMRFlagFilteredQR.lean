import KroneckerBLMMRFlagQR
import KroneckerBLMMRTowerStep
import KroneckerBLMMRFlagCentral

/-!
# Triangularization in the order of the flag jumps

The coordinate equivalence on a central space need not list its
labels in increasing order. Rank their jump times in the image of
the time function and use this permutation for the QR decomposition.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped Matrix BigOperators

private theorem rank_permutation {n : ℕ} (w : Fin n → ℕ) (hw : Function.Injective w) :
    ∃ e : Fin n ≃ Fin n, ∀ i j, w i < w j → e i < e j := by
  let J := Finset.univ.image w
  let p : Fin n → J := fun i => ⟨w i, Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have hp : Function.Bijective p := by
    constructor
    · intro i j he
      exact hw (congrArg Subtype.val he)
    · rintro ⟨l,hl⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hl
      exact ⟨i,Subtype.ext hi⟩
  let q := Equiv.ofBijective p hp
  have hc : J.card = n := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr q.symm
  let s := J.orderIsoOfFin hc
  refine ⟨q.trans s.symm.toEquiv,?_⟩
  intro i j hij
  exact s.symm.strictMono (show q i < q j from hij)

theorem filtered_qr (R : Finset Label) (t : Bool)
    (g : (Matrix (Fin (size t R)) (Fin (size t R)) ℂ)ˣ) :
    ∃ Q : Matrix (Fin (size t R)) (Fin (size t R)) ℂ, Qᴴ * Q = 1 ∧
      ∀ k x, x ∈ stepSpace R t k →
        (centralEquiv R t).symm ((Q * g.val).mulVec (centralEquiv R t x)) ∈ stepSpace R t k := by
  let d : ↥(part t R) ≃ Fin (size t R) := (part t R).equivFin
  let w : Fin (size t R) → ℕ := fun i => (d.symm i).val.2
  have hw : Function.Injective w := by
    intro i j he
    have hi : (d.symm i).val.1 = t := (Finset.mem_filter.mp (d.symm i).property).2
    have hj : (d.symm j).val.1 = t := (Finset.mem_filter.mp (d.symm j).property).2
    exact d.symm.injective (Subtype.ext (Prod.ext (hi.trans hj.symm) he))
  obtain ⟨e,he⟩ := rank_permutation w hw
  obtain ⟨Q,hq,hzero⟩ := qr_ordered g e
  refine ⟨Q,hq,?_⟩
  intro k x hx
  rw [mem_stepSpace] at hx ⊢
  intro i hi
  change (∑ j : Fin (size t R), (Q * g.val) (d i) j * x (d.symm j)) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : k < w j
  · rw [hx (d.symm j) hj, mul_zero]
  · have hwi : k < w (d i) := by
      rw [show w (d i) = i.val.2 by simp [w]]
      exact hi
    have hlt := he j (d i) (lt_of_le_of_lt (le_of_not_gt hj) hwi)
    rw [hzero (d i) j hlt, zero_mul]

end BLMMRPrimitive.Flags
