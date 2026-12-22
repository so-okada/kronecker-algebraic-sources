import RayGluing

/-!
# Limits of sections

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

variable {X : Type} [TopologicalSpace X]

/-- Every point admits arbitrarily small open neighborhoods in which
the part of the dense stratum is preconnected. -/
def ConnectedApproach (U : Set X) : Prop :=
  ∀ x : X, ∀ V : Set X, IsOpen V → x ∈ V →
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ IsPreconnected (U ∩ W)

def sectionLimits (U : Set X) (f : X → ℝ) : Set (X × ℝ) :=
  closure ((fun x => (x, f x)) '' U)

/-- If two limiting heights occur, so does every intermediate height. -/
theorem section_limits_interval {U : Set X} {f : X → ℝ}
    (hu : ConnectedApproach U) (hf : ContinuousOn f U)
    {x : X} {a b : ℝ} (ha : (x, a) ∈ sectionLimits U f)
    (hb : (x, b) ∈ sectionLimits U f) :
    Ioo a b ⊆ {s | (x, s) ∈ sectionLimits U f} := by
  intro t ht
  apply mem_closure_iff.mpr
  intro O ho hx
  let V := (fun y => (y, t)) ⁻¹' O
  obtain ⟨W, hw, hxw, hwv, hc⟩ := hu x V (ho.preimage (continuous_id.prodMk continuous_const)) hx
  obtain ⟨_, ⟨hy, hyt⟩, y, hyu, rfl⟩ := mem_closure_iff.mp ha
    (W ×ˢ Iio t) (hw.prod isOpen_Iio) ⟨hxw, ht.1⟩
  obtain ⟨_, ⟨hz, hzt⟩, z, hzu, rfl⟩ := mem_closure_iff.mp hb
    (W ×ˢ Ioi t) (hw.prod isOpen_Ioi) ⟨hxw, ht.2⟩
  have hc' := (hc.image f (hf.mono inter_subset_left)).ordConnected
  have hm : t ∈ f '' (U ∩ W) :=
    hc'.out (show f y ∈ f '' (U ∩ W) from ⟨y, ⟨hyu, hy⟩, rfl⟩)
      (show f z ∈ f '' (U ∩ W) from ⟨z, ⟨hzu, hz⟩, rfl⟩)
      ⟨(show f y < t from hyt).le, (show t < f z from hzt).le⟩
  obtain ⟨w, hwu, rfl⟩ := hm
  exact ⟨_, hwv hwu.2, w, hwu.1, rfl⟩

theorem section_limits_unique {U : Set X} {f : X → ℝ}
    (hu : ConnectedApproach U) (hf : ContinuousOn f U)
    (finite : ∀ x, {s | (x, s) ∈ sectionLimits U f}.Finite)
    {x : X} {a b : ℝ} (ha : (x, a) ∈ sectionLimits U f)
    (hb : (x, b) ∈ sectionLimits U f) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (Set.Ioo_infinite h ((finite x).subset (section_limits_interval hu hf ha hb))).elim
  · exact h
  · exact (Set.Ioo_infinite h ((finite x).subset (section_limits_interval hu hf hb ha))).elim

/-- A closed relation restricted to a compact range has closed projection. -/
theorem closed_height_projection {G : Set (X × ℝ)} (hg : IsClosed G)
    {K : Set ℝ} (hk : IsCompact K) :
    IsClosed {x | ∃ t ∈ K, (x, t) ∈ G} := by
  let := isCompact_iff_compactSpace.mp hk
  let p := fun z : K × X => (z.2, z.1.val)
  have cp : Continuous p := continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)
  have eq : {x | ∃ t ∈ K, (x, t) ∈ G} = Prod.snd '' (p ⁻¹' G) := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨(⟨t, ht⟩, x), hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.1.val, z.1.property, hz⟩
  rw [eq]
  exact compact_projection_closed _ (hg.preimage cp)

/-- A locally bounded graph with unique limiting heights over a dense set
extends continuously. The uniqueness proof can be geometric or algebraic. -/
theorem extend_section_of_unique_limits {U : Set X} {f : X → ℝ}
    (hd : Dense U)
    (bound : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ K : Set ℝ, IsCompact K ∧ MapsTo f (U ∩ W) K)
    (unique : ∀ x a b, (x, a) ∈ sectionLimits U f → (x, b) ∈ sectionLimits U f → a = b) :
    ∃ g : C(X, ℝ), EqOn g f U ∧ ∀ x t, (x, t) ∈ sectionLimits U f ↔ g x = t := by
  have hc : IsClosed (sectionLimits U f) := isClosed_closure
  have orig (x) (hx : x ∈ U) : (x, f x) ∈ sectionLimits U f :=
    subset_closure ⟨x, hx, rfl⟩
  have near {W : Set X} (hw : IsOpen W) {K : Set ℝ} (hk : IsCompact K)
      (h : MapsTo f (U ∩ W) K) (y) (hy : y ∈ W) :
      ∃ t ∈ K, (y, t) ∈ sectionLimits U f := by
    have sub : U ⊆ Wᶜ ∪ {z | ∃ t ∈ K, (z, t) ∈ sectionLimits U f} :=
      fun z hz => or_iff_not_imp_left.mpr fun hn =>
        ⟨f z, h ⟨hz, not_not.mp hn⟩, orig z hz⟩
    exact (closure_minimal sub (hw.isClosed_compl.union
      (closed_height_projection hc hk)) (hd y)).resolve_left (fun h' => h' hy)
  have exists_val (x) : ∃ t, (x, t) ∈ sectionLimits U f := by
    obtain ⟨W, hw, hx, K, hk, hm⟩ := bound x
    obtain ⟨t, _, ht⟩ := near hw hk hm x hx
    exact ⟨t, ht⟩
  choose g hg using exists_val
  have uniq (x t) : (x, t) ∈ sectionLimits U f ↔ g x = t :=
    ⟨unique x (g x) t (hg x), fun h => h ▸ hg x⟩
  refine ⟨⟨g, ?_⟩, fun x hx => (uniq x _).mp (orig x hx), uniq⟩
  apply continuous_def.mpr
  intro O ho
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨W, hw, hxw, K, hk, hm⟩ := bound x
  let A := {y | ∃ t ∈ K ∩ Oᶜ, (y, t) ∈ sectionLimits U f}
  have ha : IsClosed A := closed_height_projection hc (hk.inter_right ho.isClosed_compl)
  refine ⟨W ∩ Aᶜ, ?_, hw.inter ha.isOpen_compl, hxw, ?_⟩
  · rintro y ⟨hy, hn⟩
    obtain ⟨t, ht, hyt⟩ := near hw hk hm y hy
    change g y ∈ O
    rw [(uniq y t).mp hyt]
    by_contra hn'
    exact hn ⟨t, ⟨ht, hn'⟩, hyt⟩
  · rintro ⟨t, ht, hxt⟩
    exact ht.2 ((uniq x t).mp hxt ▸ (show g x ∈ O from hx))

/-- Local boundedness, a connected approach and finite possible limits
produce a continuous extension. The arbitrary values of f off U are ignored. -/
theorem extend_section_of_finite_limits {U : Set X} {f : X → ℝ}
    (hd : Dense U) (hu : ConnectedApproach U) (hf : ContinuousOn f U)
    (bound : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ K : Set ℝ, IsCompact K ∧ MapsTo f (U ∩ W) K)
    (finite : ∀ x, {s | (x, s) ∈ sectionLimits U f}.Finite) :
    ∃ g : C(X, ℝ), EqOn g f U ∧ ∀ x t, (x, t) ∈ sectionLimits U f ↔ g x = t :=
  extend_section_of_unique_limits hd bound fun _ _ _ => section_limits_unique hu hf finite

end KingDimcaExperiment

#print axioms KingDimcaExperiment.section_limits_interval
#print axioms KingDimcaExperiment.section_limits_unique
#print axioms KingDimcaExperiment.closed_height_projection
#print axioms KingDimcaExperiment.extend_section_of_finite_limits
#print axioms KingDimcaExperiment.extend_section_of_unique_limits
