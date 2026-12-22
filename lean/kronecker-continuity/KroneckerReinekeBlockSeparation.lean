import KroneckerReinekeBlockRows
import KroneckerReinekeBlockForm

/-! The determinant detects singularity of the constrained block operator.

This step enters the separation of stable Kronecker orbits in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Block
open Reineke.Coordinates Reineke.Incidence KroneckerAllMPublishedDatum
open KroneckerFiniteQuiverHom KroneckerReflectionPairModel
open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler Matrix

variable {m a b t l n : ℕ}

def pair (M : Ambient (datum m a b)) : PairRep m a b :=
  fun j => Matrix.toLin' (arrow M j)

def flatten (v : Input a t) : Fin a × Slots a t → ℂ := fun u => v u.2 u.1

theorem block_apply (w : Coeff m l (Slots a t)) (M : Ambient (datum m a b))
    (v : Input a t) (k : Fin b) (i : Fin l) :
    (block w M *ᵥ flatten v) (k,i) = action (pair M) v (w i) k := by
  change (∑ u, block w M (k,i) u * flatten v u) =
    (∑ r, ∑ j, w i r j • pair M j (v r)) k
  simp only [Fintype.sum_prod_type, entry, flatten, Finset.sum_mul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, pair, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem singular_iff (e : Out b l ≃ Fin a × Slots a t)
    (w : Coeff m l (Slots a t)) (M : Ambient (datum m a b)) :
    (square e w M).det = 0 ↔
      ∃ v : Input a t, v ≠ 0 ∧ ∀ i, action (pair M) v (w i) = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x,hx,h⟩
    let v : Input a t := fun r k => x (e.symm (k,r))
    refine ⟨v,fun hv => hx ?_,?_⟩
    · funext i
      have hi := congrFun (congrFun hv (e i).2) (e i).1
      simpa [v] using hi
    · unfold square at h
      rw [Matrix.submatrix_mulVec_equiv] at h
      intro i
      funext k
      rw [← block_apply]
      exact congrFun h (k,i)
  · rintro ⟨v,hv,h⟩
    refine ⟨flatten v ∘ e,fun hx => hv ?_,?_⟩
    · funext r k
      have hk := congrFun hx (e.symm (k,r))
      simpa [flatten] using hk
    · unfold square
      rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id, Function.comp_id]
      funext ⟨k,i⟩
      rw [block_apply,h]
      rfl

theorem unlinked {M N : Matrices (datum m a b)}
    (h : ¬ orbitRel (datum m a b).source (datum m a b).target
      (datum m a b).dimension (datum m a b).weight M N) :
    Unlinked (pair N.val) (pair M.val) := by
  intro f g hfg
  let u : Morphism (rep N) (rep M) :=
    { map := fun v => Fin.cases (motive := fun i : Fin 2 =>
        Space ((datum m a b).dimension i) →ₗ[ℂ] Space ((datum m a b).dimension i))
        f (fun _ => g) v
      commutes := hfg }
  by_contra hf
  have hu : u.map ≠ 0 := fun hz => hf (congrFun hz (0 : Fin 2))
  apply h
  exact (complex_orbit_iff_iso _ _ _ M.val N.val).mpr
    ⟨(stableIso N.property M.property u hu).symm⟩

theorem stable_pair (M : Matrices (datum m a b)) : PairStable (pair M.val) :=
  (KroneckerReflectionPairStability.stable_iff _).mp M.property

/-- A single character degree works simultaneously for all ordered
pairs of stable orbits of the specified dimensions. -/
def degree (a : ℕ) := 2*a*a+1

theorem det_separates (ha : 0 < a) (hb : 0 < b)
    (M : Matrices (datum m a b)) (N : Ambient (datum m a b))
    (hu : Unlinked (pair N) (pair M.val)) :
    ∃ f : Form (datum m a b) (degree a),
      readForm f M ≠ 0 ∧ value (D := datum m a b) f.poly N = 0 := by
  let n := degree a
  have hn : 2*a*a < n := Nat.lt_succ_self _
  have hna : a ≤ n := by
    have := Nat.mul_le_mul_left a ha
    unfold n degree
    nlinarith
  let t := n*b-a
  have ht : a+t = n*b := Nat.add_sub_of_le (hna.trans (Nat.le_mul_of_pos_right _ hb))
  obtain ⟨w,hN,hM⟩ := exists_rows _ _ (stable_pair M) hu hn ht
  have hc : Fintype.card (Slots a t) = n*b := by simpa [Slots] using ht
  let e : Out b (n*a) ≃ Fin a × Slots a t :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_prod, hc, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      ring)
  refine ⟨detForm e w hc, ?_, ?_⟩
  · change value (D := datum m a b) (polynomial e w) M.val ≠ 0
    rw [value_det, ne_eq, singular_iff]
    exact fun ⟨v,hv,h⟩ => hv (hM v h)
  · change value (D := datum m a b) (polynomial e w) N = 0
    rw [value_det, singular_iff]
    exact ⟨frame a t,frame_ne ha,hN⟩

end Reineke.Block
