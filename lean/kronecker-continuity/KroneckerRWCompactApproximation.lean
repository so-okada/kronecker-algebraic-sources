import KingDimcaProof
import Mathlib.Topology.MetricSpace.Thickening

/-! Two compact semialgebraic sets. If the larger one can be homotoped
arbitrarily close to the smaller one while fixing it pointwise, the
inclusion is a homotopy equivalence. The approximate neighborhood maps
come from the colored patches of the King–Dimca proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TorusLocalization
open Set Metric KingDimcaExperiment TauCeti ContinuousMap

variable {J : Type} [Fintype J] {A B : Set (J → ℝ)}

theorem close_homotopic (hk : IsCompact A) (hs : IsSemialgebraic A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f g : C(↥A, ↥A), (∀ x, dist (f x).val (g x).val < ε) →
      f.Homotopic g := by
  obtain ⟨U,ho,hu,r,hr⟩ := compact_semialgebraic_domination hk hs
  obtain ⟨ε,hε,hsub⟩ := hk.exists_thickening_subset_open ho hu
  let j : C(↥A, ↥U) := ⟨fun x => ⟨x.val,hu x.property⟩,continuous_subtypeVal.subtype_mk _⟩
  refine ⟨ε,hε,fun f g h => ?_⟩
  let L := fun z : unitInterval × ↥A =>
    (g z.2).val + (1 - z.1.val) • ((f z.2).val - (g z.2).val)
  have mem (z : unitInterval × ↥A) : L z ∈ U := by
    apply hsub
    refine mem_thickening_iff.mpr ⟨_,(g z.2).property,?_⟩
    rw [dist_eq_norm]
    unfold L
    rw [add_sub_cancel_left, norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr z.1.property.2)]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ z.1.property.1)) ?_
    rw [← dist_eq_norm]
    exact h z.2
  have H : (j.comp f).Homotopic (j.comp g) := by
    refine ⟨⟨⟨fun z => ⟨L z,mem z⟩,(show Continuous L by unfold L; fun_prop).subtype_mk _⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
    · change L (0,x) = (f x).val
      simp [L]
    · change L (1,x) = (g x).val
      simp [L]
  exact (hr.comp (Homotopic.refl f)).symm.trans
    (((Homotopic.refl r).comp H).trans (hr.comp (Homotopic.refl g)))

theorem small_neighborhood_map (hk : IsCompact B) (hs : IsSemialgebraic B)
    (ε : ℝ) (he : 0 < ε) :
    ∃ W : Set (J → ℝ), IsOpen W ∧ B ⊆ W ∧
      ∃ g : C(J → ℝ, J → ℝ), ∃ f : C(↥B, ↥B),
        (∀ x : B, (f x).val = g x.val) ∧ f.Homotopic (ContinuousMap.id _) ∧
        ∀ x ∈ W, g x ∈ B ∧ dist (g x) x < ε := by
  classical
  obtain ⟨ρ,hρ,data⟩ := process_colors hk hs Finset.univ ε he
  obtain ⟨ι,inst,c,p,τ,cover,loc,dis⟩ := colored_patches hk hρ
  obtain ⟨g,f,eq,hom,bd,good⟩ := data ι c p τ loc dis
  let W := interior (g ⁻¹' B) ∩ {x | dist (g x) x < ε}
  have ho : IsOpen W := isOpen_interior.inter
    (isOpen_lt (g.continuous.dist continuous_id) continuous_const)
  refine ⟨W,ho,?_,g,f,eq,hom,fun x hx => ⟨show x ∈ g ⁻¹' B from interior_subset hx.1,hx.2⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  exact ⟨mem_interior_iff_mem_nhds.mpr (good x hx ⟨i,Finset.mem_univ _,hi⟩),bd x hx⟩

theorem compact_equivalence (ha : IsCompact A) (sa : IsSemialgebraic A)
    (hb : IsCompact B) (sb : IsSemialgebraic B) (sub : B ⊆ A)
    (shrink : ∀ W : Set (J → ℝ), IsOpen W → B ⊆ W → ∃ c : C(↥A, ↥A),
      c.Homotopic (ContinuousMap.id _) ∧ (∀ x, (c x).val ∈ W) ∧
      ∀ x : A, x.val ∈ B → c x = x) :
    Nonempty (HomotopyEquiv ↥A ↥B) := by
  obtain ⟨ε,hε,close⟩ := close_homotopic ha sa
  obtain ⟨W,ho,hw,g,f,eq,hom,bd⟩ := small_neighborhood_map hb sb ε hε
  obtain ⟨c,hc,near,fix⟩ := shrink W ho hw
  let i : C(↥B, ↥A) := ⟨fun x => ⟨x.val,sub x.property⟩,continuous_subtypeVal.subtype_mk _⟩
  let r : C(↥A, ↥B) := ⟨fun x => ⟨g (c x).val,(bd _ (near x)).1⟩,
    (g.continuous.comp (continuous_subtypeVal.comp c.continuous)).subtype_mk _⟩
  have h : r.comp i = f := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change g (c (i x)).val = (f x).val
    rw [fix (i x) x.property,eq]
    rfl
  refine ⟨⟨r,i,(close _ c (fun x => (bd _ (near x)).2)).trans hc,?_⟩⟩
  rw [h]
  exact hom

end TorusLocalization
