import KroneckerBLMMRTowerCount
import KroneckerBLMMRTowerCanonical
import KroneckerBLMMRTowerEnd
import KroneckerBLMMREulerCharts
import KroneckerBLMMRFlagFineCovers

/-!
# Building both arms from single flag steps

Each advance removes exactly one remaining label on the selected arm.
Starting at the central orbit space, first exhaust the false arm and
then the true arm. The successive fibre ranks are the decreasing tail
cardinalities, independently of any gaps between labels.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

def Products (m : ℕ) (R : Finset Label) : Prop :=
  ∀ (K : Cut) (t : Bool) (i : Rest R K t), First i → Lifts m R K →
    LocalProduct (Partial m R K) (Partial m R (advance K t i.val.val.2))
      (lines (Fintype.card (Rest R K t))) ∧ Lifts m R (advance K t i.val.val.2)

private theorem arm {m : ℕ} {R : Finset Label} (h : Products m R) (t : Bool)
    (n : ℕ) (K : Cut) (hn : (tail R K t).card = n) (hl : Lifts m R K) :
    ∃ H : Cut, tail R H t = ∅ ∧ (∀ s, s ≠ t → tail R H s = tail R K s) ∧
      Lifts m R H ∧ ProjectiveTower n (Partial m R K) (Partial m R H) := by
  induction n generalizing K with
  | zero =>
    exact ⟨K, Finset.card_eq_zero.mp hn, fun _ _ => rfl, hl,
      ProjectiveTower.zero (Homeomorph.refl _)⟩
  | succ n ih =>
    have hp : 0 < (tail R K t).card := by rw [hn]; exact Nat.succ_pos _
    obtain ⟨i, hi⟩ := exists_first (Finset.card_pos.mp hp)
    obtain ⟨b, l⟩ := h K t i hi hl
    have he : Fintype.card (Rest R K t) = n + 1 := by
      simpa only [Rest, Fintype.card_coe] using hn
    rw [he] at b
    have hn' : (tail R (advance K t i.val.val.2) t).card = n :=
      Nat.succ.inj ((card_advance i hi).trans hn)
    obtain ⟨H, ht, ho, hh, p⟩ := ih _ hn' l
    exact ⟨H, ht, fun s hs => (ho s hs).trans (tail_other i hs), hh,
      ProjectiveTower.step b p⟩

private theorem move_base {n : ℕ} {X Y Z : TopCat.{0}}
    (p : ProjectiveTower n Y Z) (e : X ≃ₜ Y) : ProjectiveTower n X Z := by
  cases p with
  | zero f => exact ProjectiveTower.zero (e.trans f)
  | step b q => exact ProjectiveTower.step (LocalProduct.changeBase e b) q

private theorem move_target {n : ℕ} {X Y Z : TopCat.{0}}
    (p : ProjectiveTower n X Y) (e : Y ≃ₜ Z) : ProjectiveTower n X Z := by
  induction p with
  | zero f => exact ProjectiveTower.zero (f.trans e)
  | step b _ ih => exact ProjectiveTower.step b (ih e)

theorem final_charts {m : ℕ} {R : Finset Label} (hr : R.Nonempty)
    (h : Products m R) : FinalCharts m (size false R) (size true R) R := by
  obtain ⟨K, hk, hs, hl, p⟩ :=
    arm h false (size false R) 0 (tail_zero R false) (start_lifts m R hr)
  have hn : (tail R K true).card = size true R := by
    rw [hs true (by decide), tail_zero]
  obtain ⟨H, hh, ht, _, q⟩ := arm h true (size true R) K hn hl
  have hempty (t : Bool) : tail R H t = ∅ := by
    cases t
    · exact (ht false (by decide)).trans hk
    · exact hh
  obtain ⟨e⟩ := start_homeomorph m R
  obtain ⟨d⟩ := end_homeomorph m hempty
  exact ⟨Partial m R K, move_base p e, move_target q d⟩

end BLMMRPrimitive.Flags.Tower
end
