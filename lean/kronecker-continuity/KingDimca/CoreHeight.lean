import SemialgebraicOrbits

/-!
# Height bounds for the core

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Metric KroneckerCanonicalStableOrbit

theorem core_strict {σ : Type} [Fintype σ] {S : Set (σ → ℝ)} {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b) :
    compactCore S a a⁻¹ ⊆ interior (compactCore S b b⁻¹) := by
  rintro x ⟨hx, hd⟩
  have hi : b⁻¹ < a⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt (show 0 < a by linarith) hab
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨min (b - a) (a⁻¹ - b⁻¹), lt_min (by linarith) (by linarith), ?_⟩
  intro w hw
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (mem_ball.mp hw)
  constructor
  · have ht := dist_triangle w x 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  · intro y hy
    rw [dist_comm] at h2
    linarith [hd y hy, dist_triangle x w y]

variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "Q" => space s t d θ
local notation "P" => realProject s t d θ
local notation "RelS" => realStableOrbitLocus s t d θ

def coreImage (a : ℝ) : Set Q :=
  P '' ((Subtype.val : S → I → ℝ) ⁻¹' compactCore S a a⁻¹)

local notation "C" => coreImage s t d θ

def radii (y : Q) : Set ℝ := {a | 1 ≤ a ∧ y ∈ C a}
local notation "B" => radii s t d θ

def coreHeight (y : Q) : ℝ := sInf (B y)
local notation "H" => coreHeight s t d θ

theorem radii_nonempty (y : Q) : (B y).Nonempty := by
  obtain ⟨x, rfl⟩ := ((project_surjective s t d θ).comp
    (stableRealHomeomorph s t d θ).surjective) y
  obtain ⟨a, e, ha, he, hx⟩ := interior_core (isOpen_realStableLocus s t d θ) x.property
  have he' : e = a⁻¹ := mul_left_cancel₀ (show a ≠ 0 by linarith)
    (he.trans (mul_inv_cancel₀ (show a ≠ 0 by linarith)).symm)
  subst e
  exact ⟨a, ha, x, show x.val ∈ compactCore S a a⁻¹ from interior_subset hx, rfl⟩

theorem coreHeight_ge (y : Q) : 1 ≤ H y :=
  le_csInf (radii_nonempty s t d θ y) (fun _ h => h.1)

theorem coreHeight_le {y : Q} {a : ℝ} (ha : 1 ≤ a) (hy : y ∈ C a) : H y ≤ a :=
  csInf_le (show BddBelow (B y) from ⟨1, fun _ h => h.1⟩) (show a ∈ B y from ⟨ha, hy⟩)

theorem coreImage_compact {a : ℝ} (ha : 1 ≤ a) : IsCompact (C a) := by
  let : CompactSpace (compactCore S a a⁻¹) :=
    isCompact_iff_compactSpace.mp (compactCore_isCompact _ _ _)
  let j : compactCore S a a⁻¹ → S := fun x =>
    ⟨x.val, compactCore_subset S a a⁻¹ (inv_pos.mpr (by linarith)) x.property⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  convert (isCompact_range hj).image (project_real_continuous s t d θ) using 1
  unfold coreImage
  apply congrArg (Set.image P)
  ext x
  constructor
  · intro hx
    exact ⟨⟨x.val, hx⟩, rfl⟩
  · rintro ⟨w, rfl⟩
    exact w.property

theorem height_interior {y : Q} {b : ℝ} (h : H y < b) : y ∈ interior (C b) := by
  obtain ⟨a, ⟨ha, x, hx, rfl⟩, hab⟩ := exists_lt_of_csInf_lt (radii_nonempty s t d θ y) h
  have hop : IsOpenMap P :=
    (isOpen_project s t d θ).comp (stableRealHomeomorph s t d θ).isOpenMap
  apply interior_maximal (image_mono (preimage_mono interior_subset))
    (hop _ (isOpen_interior.preimage continuous_subtypeVal))
  exact ⟨x, core_strict ha hab hx, rfl⟩

theorem continuous_coreHeight : Continuous H := by
  let := stableOrbit_t2Space s t d θ
  rw [OrderTopology.continuous_iff]
  intro a
  apply And.symm
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨b, hb, hba⟩ := exists_between (show H y < a from hy)
    have h1 := (coreHeight_ge s t d θ y).trans hb.le
    exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (height_interior s t d θ hb))
      (fun _ hz => (coreHeight_le s t d θ h1 hz).trans_lt hba)
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    by_cases h : 1 ≤ a
    · obtain ⟨b, hab, hb⟩ := exists_between (show a < H y from hy)
      have h1 := h.trans hab.le
      have hm : y ∉ C b := fun hz => hb.not_ge (coreHeight_le s t d θ h1 hz)
      apply Filter.mem_of_superset
        ((coreImage_compact s t d θ h1).isClosed.isOpen_compl.mem_nhds hm)
      intro z hz
      exact lt_of_not_ge fun he => hz (interior_subset (height_interior s t d θ (he.trans_lt hab)))
    · exact Filter.mem_of_superset Filter.univ_mem
        (fun z _ => (lt_of_not_ge h).trans_le (coreHeight_ge s t d θ z))

theorem proper_coreHeight : IsProperMap H := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_coreHeight s t d θ, ?_⟩
  intro K hk
  obtain ⟨a, ha⟩ := hk.bddAbove
  let b := max 1 a + 1
  have hb : 1 ≤ b := by unfold b; linarith [le_max_left (1 : ℝ) a]
  apply (coreImage_compact s t d θ hb).of_isClosed_subset
    (hk.isClosed.preimage (continuous_coreHeight s t d θ))
  intro y hy
  exact interior_subset (height_interior s t d θ (lt_of_le_of_lt
    ((ha hy).trans (le_max_right 1 a)) (lt_add_one _)))

#print axioms KingDimcaExperiment.core_strict
#print axioms KingDimcaExperiment.radii_nonempty
#print axioms KingDimcaExperiment.coreImage_compact
#print axioms KingDimcaExperiment.continuous_coreHeight
#print axioms KingDimcaExperiment.proper_coreHeight

open MvPolynomial TauCeti

def radiusLower (x : I → ℝ) (c : ℝ) : Prop :=
  ∀ a e : ℝ, feasibleCore S (relationFiber RelS x) a e → c ≤ a

local notation "low" => radiusLower s t d θ

theorem radiusLower_iff (x : S) (c : ℝ) : low x.val c ↔ c ≤ H (P x) := by
  constructor
  · intro h
    apply le_csInf (radii_nonempty s t d θ (P x))
    rintro a ⟨ha, z, hz, he⟩
    exact h a a⁻¹ ⟨ha, mul_inv_cancel₀ (by linarith), z.val,
      (realFiber_iff s t d θ x _).mpr ⟨z.property, he.symm⟩, hz⟩
  · intro h a e he
    obtain ⟨ha, hae, z, hz, hc⟩ := he
    obtain ⟨hs, hp⟩ := (realFiber_iff s t d θ x _).mp hz
    have he' : e = a⁻¹ := mul_left_cancel₀ (show a ≠ 0 by linarith)
      (hae.trans (mul_inv_cancel₀ (show a ≠ 0 by linarith)).symm)
    subst e
    exact h.trans (coreHeight_le s t d θ ha ⟨⟨z, hs⟩, hc, hp.symm⟩)

theorem radiusLower_semi {τ : Type} (u : I → τ) (v : τ) :
    IsSemialgebraic {w : τ → ℝ | low (w ∘ u) (w v)} := by
  let J := (τ ⊕ Bool) ⊕ I
  let a : J := .inl (.inr false)
  let b : J := .inl (.inr true)
  let j : I ⊕ I → J := Sum.elim (fun i => .inl (.inl (u i))) Sum.inr
  have h1 := TauCeti.isSemialgebraic_eval_nonneg (R := ℝ) (X a - 1)
  have h2 := TauCeti.isSemialgebraic_eval_eq_zero (R := ℝ) (X a * X b - 1)
  have hp := parametricCore (realStableLocus_isSemialgebraic s t d θ)
    (Sum.inr : I → J) (X a) (X b)
  have hq := TauCeti.isSemialgebraic_eval_nonneg (R := ℝ) (X a - X (.inl (.inl v)))
  have hr := (realStableOrbitLocus_isSemialgebraic s t d θ).preimage_comp j
  convert (((h1.inter (h2.inter (hr.inter hp))).compl.union hq).setOf_forall_sumElim).setOf_forall_sumElim
    using 1
  ext w
  have heq (k : Bool → ℝ) (z : I → ℝ) :
      (fun i => Sum.elim (Sum.elim w k) z (j i)) = Sum.elim (w ∘ u) z := by
    funext i
    cases i <;> rfl
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff,
    mem_preimage, map_sub, map_mul, map_one, eval_X, sub_nonneg, sub_eq_zero,
    or_iff_not_imp_left, not_not, Function.comp_def, heq]
  constructor
  · intro h k z hz
    exact h (k false) (k true) ⟨hz.1, hz.2.1, z, hz.2.2⟩
  · intro h r e he
    obtain ⟨z, hz⟩ := he.2.2
    exact h (fun i => if i then e else r) z ⟨he.1, he.2.1, hz⟩

open scoped Classical in
def realHeight (x : I → ℝ) := if hx : x ∈ S then H (P ⟨x, hx⟩) else 0

theorem realHeight_val (x : S) : realHeight s t d θ x.val = H (P x) := by
  simp [realHeight, x.property]

theorem realHeight_semi :
    IsSemialgebraicOn (fun x (_ : Unit) => realHeight s t d θ x) S := by
  apply scalar_semi_iff.mpr
  have hl := radiusLower_semi s t d θ (Sum.inl : I → I ⊕ Unit) (.inr ())
  have hm := radiusLower_semi s t d θ (Sum.inl ∘ Sum.inl : I → (I ⊕ Unit) ⊕ Unit) (.inr ())
  have hu := TauCeti.isSemialgebraic_eval_nonneg (R := ℝ)
    (X (Sum.inl (Sum.inr ()) : (I ⊕ Unit) ⊕ Unit) - X (.inr ()))
  convert ((realStableLocus_isSemialgebraic s t d θ).preimage_comp Sum.inl).inter
    (hl.inter (hm.compl.union hu).setOf_forall_sumElim) using 1
  ext w
  simp only [scalarGraph, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage,
    eval_X, map_sub, sub_nonneg, or_iff_not_imp_left, not_not]
  apply and_congr_right
  intro hx
  let x : S := ⟨w ∘ Sum.inl, hx⟩
  change w (.inr ()) = realHeight s t d θ x.val ↔ low x.val (w (.inr ())) ∧
    ∀ y : Unit → ℝ, low x.val (y ()) → y () ≤ w (.inr ())
  rw [realHeight_val, radiusLower_iff]
  constructor
  · intro h
    exact ⟨h.le, fun y hy => ((radiusLower_iff s t d θ x _).mp hy).trans h.ge⟩
  · rintro ⟨h, hh⟩
    exact le_antisymm h (hh (fun _ => H (P x)) ((radiusLower_iff s t d θ x _).mpr le_rfl))

end KingDimcaExperiment
#print axioms KingDimcaExperiment.radiusLower_iff
#print axioms KingDimcaExperiment.radiusLower_semi
#print axioms KingDimcaExperiment.realHeight_semi
