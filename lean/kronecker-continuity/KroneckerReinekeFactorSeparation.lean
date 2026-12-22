import KroneckerReinekeFactorInduction
import KroneckerReinekeProjBundle

/-! Positive-degree separation of a stable orbit from every other
numerically semistable representation of the same Kronecker dimension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Reineke.Factors
open Reineke.Coordinates Reineke.Incidence Reineke.Block KroneckerAllMPublishedDatum
open Module MeasureTheory KroneckerFiniteQuiverHom KroneckerReflectionPairModel
open KroneckerReflectionPairSubrepresentations KroneckerPublishedModuli
open KroneckerStableOrbitEuler KroneckerRingQuiverFamilies
variable {m a b : ℕ}

theorem weak_pair (A : Ambient (datum m a b)) (hs : Semi (datum m a b) A) :
    Weak a b (pair A) := by
  intro U W h
  have hu : finrank ℂ U ≤ a := by simpa [Space] using U.finrank_le
  have hw : finrank ℂ W ≤ b := by simpa [Space] using W.finrank_le
  by_cases h0 : 0 < finrank ℂ U + finrank ℂ W
  · by_cases hp : finrank ℂ U + finrank ℂ W < a+b
    · have hn : Semistable (KroneckerCanonicalKroneckerModuli.character a b)
          (KroneckerReflectionPairModel.toRepresentation (pair A)) := hs
      have H := hn.2 (ofPair (pair A) U W h)
      have ht : (∑ v : Fin 2, KroneckerCanonicalKroneckerModuli.dimension a b v) = a+b :=
        by simp [Fin.sum_univ_two,KroneckerCanonicalKroneckerModuli.dimension]
      rw [ofPair_size,ofPair_weight,ht] at H
      exact_mod_cast sub_nonpos.mp (H h0 hp)
    · rw [show finrank ℂ U = a by omega,show finrank ℂ W = b by omega,Nat.mul_comm]
  · rw [show finrank ℂ U = 0 by omega,Nat.mul_zero]
    exact Nat.zero_le _

theorem separate (ha : 0 < a) (hb : 0 < b) (N : Matrices (datum m a b))
    (A : Ambient (datum m a b)) (hs : Semi (datum m a b) A)
    (ho : ¬ ∃ g : Gauge (datum m a b).dimension ℂ,
      gauge (datum m a b).source (datum m a b).target (datum m a b).dimension g N.val = A) :
    ∃ f : Form (datum m a b) (degree a),
      value (D := datum m a b) f.poly A ≠ 0 ∧ readForm f N = 0 := by
  by_cases h : Strict a b (pair A)
  · have hp : PairStable (pair A) := by
      intro U W hi hn hl
      apply sub_neg.mpr
      exact_mod_cast h U W hi hn hl
    let M : Matrices (datum m a b) := ⟨A,(KroneckerReflectionPairStability.stable_iff _).mpr hp⟩
    have hne : ¬ orbitRel (datum m a b).source (datum m a b).target
        (datum m a b).dimension (datum m a b).weight M N :=
      fun he => ho (orbitRel_symm _ _ _ _ he)
    exact det_separates ha hb M N.val (unlinked hne)
  let n := degree a
  have hn : 2*a*a < n := Nat.lt_succ_self _
  have hna : a ≤ n := by unfold n degree; nlinarith
  let t := n*b-a
  have ht : a+t = n*b := Nat.add_sub_of_le (hna.trans (Nat.le_mul_of_pos_right _ hb))
  let E := rows (pair N.val) t
  borelize (Fin (n*a) → E)
  let μ : Measure (Fin (n*a) → E) := Measure.addHaar
  have H := generic_good μ ha (stable_pair N) hn ht (pair A)
    (weak_pair A hs) (Nat.mul_comm b a) le_rfl (.inr h)
  obtain ⟨w,hw⟩ := H.exists
  let c := fun i => (w i).val
  have hc : Fintype.card (Slots a t) = n*b := by simpa [Slots] using ht
  let e : Out b (n*a) ≃ Fin a × Slots a t :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_prod,hc,Fintype.card_fin,
        Fintype.card_fin,Fintype.card_fin]
      ring)
  refine ⟨detForm e c hc,?_,?_⟩
  · change value (D := datum m a b) (polynomial e c) A ≠ 0
    rw [value_det,ne_eq,singular_iff]
    exact fun ⟨v,hv,hv'⟩ => hv (hw v hv')
  · change value (D := datum m a b) (polynomial e c) N.val = 0
    rw [value_det,singular_iff]
    exact ⟨frame a t,frame_ne ha,fun i => (w i).property⟩

theorem separation (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    SeparatesSemistable (datum m a b) := by
  intro M A hA ho
  obtain ⟨f,hf,hf'⟩ := separate ha hb M A hA ho
  obtain ⟨g,hg⟩ := nonvanishing ha hb M
  exact ⟨⟨degree a,Nat.succ_pos _,f,g⟩,hg,hf',hf⟩

/-- The stable image of the graded Proj for every positive dimension pair. -/
theorem principal (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Bundle.Principal (datum m a b) (King.projection (King.visible ha hb)) :=
  King.kronecker_principal_of_separation m ha hb (separation m ha hb)

end Reineke.Factors
