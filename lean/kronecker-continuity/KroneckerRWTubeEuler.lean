import KroneckerRWShrinkTube

/-! A sufficiently small open displacement tube has the homotopy type
of the zero locus on a compact semialgebraic set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace TorusLocalization
open Set KingDimcaExperiment TauCeti MvPolynomial
variable {J : Type} [Fintype J] {K : Set (J → ℝ)} (p : J → J)

theorem gap_lt_semi (r : ℝ) : IsSemialgebraic {x | gap p x < r} := by
  convert isSemialgebraic_setOf_dist_eval_lt (fun i => (X i : MvPolynomial J ℝ))
    (fun i => X (p i)) (C r) using 1
  ext x
  simp [gap,Function.comp_def]

theorem gap_le_semi (r : ℝ) : IsSemialgebraic {x | gap p x ≤ r} := by
  convert isSemialgebraic_setOf_dist_eval_le (fun i => (X i : MvPolynomial J ℝ))
    (fun i => X (p i)) (C r) using 1
  ext x
  simp [gap,Function.comp_def]

theorem zeroSet_eq (K : Set (J → ℝ)) :
    zeroSet p K = K ∩ {x | gap p x ≤ 0} := by
  ext x
  exact and_congr_right fun _ => ⟨fun h => le_of_eq h, fun h => le_antisymm h dist_nonneg⟩

theorem zeroSet_semi (hs : IsSemialgebraic K) : IsSemialgebraic (zeroSet p K) := by
  rw [zeroSet_eq]
  exact hs.inter (gap_le_semi _ _)

theorem zeroSet_closed (hc : IsClosed K) : IsClosed (zeroSet p K) :=
  hc.inter (isClosed_eq (continuous_gap p) continuous_const)

theorem tube_equiv_zero (hk : IsCompact K) (hs : IsSemialgebraic K)
    {b : ℝ} (hb : 0 < b) {F : Type} [TopologicalSpace F]
    (e : annulus K p b⁻¹ ≃ₜ F × Ici b)
    (he : ∀ x, (e x).2.val = (gap p x.val)⁻¹) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(tube p K b) ↥(zeroSet p K)) := by
  have ht : IsCompact (tube p K b) := hk.inter_right
    (isClosed_le (continuous_gap p) continuous_const)
  have hz : IsCompact (zeroSet p K) := hk.inter_right
    (isClosed_eq (continuous_gap p) continuous_const)
  have sub : zeroSet p K ⊆ tube p K b :=
    fun x h => ⟨h.1,(show gap p x = 0 from h.2).le.trans (inv_pos.mpr hb).le⟩
  apply compact_equivalence ht (hs.inter (gap_le_semi _ _)) hz (zeroSet_semi _ hs) sub
  intro W ho hw
  have small : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tube p K b, gap p x ≤ δ → x ∈ W := by
    rcases (tube p K b ∩ Wᶜ).eq_empty_or_nonempty with hem | hn
    · refine ⟨1,one_pos,fun x hx _ => Classical.byContradiction fun h => ?_⟩
      exact notMem_empty x (hem ▸ (show x ∈ tube p K b ∩ Wᶜ from ⟨hx,h⟩))
    obtain ⟨x,hx,hmin⟩ := (ht.inter_right ho.isClosed_compl).exists_isMinOn hn
      (continuous_gap p).continuousOn
    have hpos : 0 < gap p x := lt_of_le_of_ne dist_nonneg
      (fun h => hx.2 (hw ⟨hx.1.1,h.symm⟩))
    refine ⟨_,half_pos hpos,fun y hy hy' => ?_⟩
    by_contra h
    exact (half_lt_self hpos).not_ge ((hmin (show y ∈ tube p K b ∩ Wᶜ from ⟨hy,h⟩)).trans hy')
  obtain ⟨δ,hδ,hsmall⟩ := small
  obtain ⟨H,h₁,_,h₀,hfix⟩ := tube_motion p e he δ hδ
  exact ⟨⟨fun x => H (0,x),by fun_prop⟩,⟨⟨H,fun _ => rfl,h₁⟩⟩,
    fun x => hsmall _ (H (0,x)).property (h₀ x),
    fun x hx => hfix x ((show gap p x.val = 0 from hx.2).le.trans hδ.le)⟩

theorem small_tube (hk : IsCompact K) (hs : IsSemialgebraic K) :
    ∃ b : ℝ, 0 < b ∧ Nonempty (ContinuousMap.HomotopyEquiv
      ↥(openTube p K b) ↥(zeroSet p K)) := by
  obtain ⟨b,hb,F,tF,e,he⟩ := gap_product hs p
  obtain ⟨u⟩ := tube_equiv_open p hb e he
  obtain ⟨v⟩ := tube_equiv_zero p hk hs hb e he
  exact ⟨b,hb,⟨u.symm.trans v⟩⟩

end TorusLocalization
