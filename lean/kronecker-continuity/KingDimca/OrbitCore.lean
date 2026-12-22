import SemialgebraicCompactCores
import CompactCoordinateSelection

/-!
# The core of the orbit space

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set
variable {σ : Type} [Fintype σ]

def feasibleCore (S F : Set (σ → ℝ)) (r e : ℝ) : Prop :=
  1 ≤ r ∧ r * e = 1 ∧ (F ∩ compactCore S r e).Nonempty

def orbitCore (S F : Set (σ → ℝ)) : Set (σ → ℝ) :=
  {y | ∀ r e, feasibleCore S F r e → y ∈ compactCore S (r + 1) (e / 2)}

theorem feasibleCore_pos {S F : Set (σ → ℝ)} {r e : ℝ} (h : feasibleCore S F r e) :
    0 < e := by
  by_contra! he
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith [h.1]) he
  linarith [h.2.1]

theorem exists_feasibleCore {S F : Set (σ → ℝ)} (hS : IsOpen S) (hf : (F ∩ S).Nonempty) :
    ∃ r e, feasibleCore S F r e := by
  obtain ⟨x, hx, hxs⟩ := hf
  obtain ⟨a, b, hb, ha, hc⟩ := exists_compactCore_of_isOpen hS hxs
  let r := max 1 (max a b⁻¹)
  have hr : 1 ≤ r := le_max_left _ _
  have hp : 0 < r := by linarith
  have hbr : b⁻¹ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨r, r⁻¹, hr, mul_inv_cancel₀ hp.ne', x, hx, ?_, ?_⟩
  · exact ha.trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro y hy
    have h := one_div_le_one_div_of_le (inv_pos.mpr hb) hbr
    exact le_trans (by simpa only [one_div, inv_inv] using h : r⁻¹ ≤ b) (hc y hy)

theorem orbitCore_meets {S F : Set (σ → ℝ)} (hS : IsOpen S) (hf : (F ∩ S).Nonempty) :
    (F ∩ orbitCore S F).Nonempty := by
  let B := {r : ℝ | ∃ e, feasibleCore S F r e}
  have hl : BddBelow B := ⟨1, fun _ h => h.choose_spec.1⟩
  have hn : B.Nonempty := exists_feasibleCore hS hf
  obtain ⟨a, ⟨b, h⟩, ha⟩ := exists_lt_of_csInf_lt hn (lt_add_one (sInf B))
  obtain ⟨x, hx, hxnorm, hxsep⟩ := h.2.2
  refine ⟨x, hx, ?_⟩
  intro r e he
  have har : a ≤ r + 1 := by linarith [csInf_le hl (show r ∈ B from ⟨e, he⟩)]
  have hbe : e / 2 ≤ b := by
    have hp := feasibleCore_pos he
    have hle := mul_le_mul_of_nonneg_right (show a ≤ 2 * r by linarith [he.1]) hp.le
    apply le_of_mul_le_mul_left _ (show 0 < a by linarith [h.1])
    nlinarith [he.2.1, h.2.1]
  exact ⟨hxnorm.trans har, fun y hy => hbe.trans (hxsep y hy)⟩

theorem orbitCore_compact_subset {S F : Set (σ → ℝ)} (hS : IsOpen S)
    (hf : (F ∩ S).Nonempty) : IsCompact (orbitCore S F) ∧ orbitCore S F ⊆ S := by
  obtain ⟨r, e, h⟩ := exists_feasibleCore hS hf
  have hsub : orbitCore S F ⊆ compactCore S (r + 1) (e / 2) := fun _ hx => hx r e h
  refine ⟨(compactCore_isCompact _ _ _).of_isClosed_subset ?_ hsub,
    hsub.trans (compactCore_subset _ _ _ (half_pos (feasibleCore_pos h)))⟩
  simp only [orbitCore, ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => (compactCore_isCompact S (a + 1) (b / 2)).isClosed
end KingDimcaExperiment
#print axioms KingDimcaExperiment.exists_feasibleCore
#print axioms KingDimcaExperiment.orbitCore_meets
#print axioms KingDimcaExperiment.orbitCore_compact_subset
