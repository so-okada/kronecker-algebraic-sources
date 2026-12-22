import KingWalterCharacter
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero

/-!
Continuous normalized isomorphisms over the orbit relation. Pullback to the
closed incidence space of unit intertwiners makes the matrix formula continuous.
The projection is a closed quotient map because its other factor is compact.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerKingCharacter
open KroneckerStableOrbitEuler KingDimcaExperiment
open scoped Matrix.Norms.Elementwise

abbrev UnitIntertwiners (D : Datum) := Metric.sphere (0 : VertexMap D.dimension ℂ) 1

def links (D : Datum) : Set (Matched D × UnitIntertwiners D) :=
  {p | commutation D.source D.target D.dimension
    p.1.val.1.val p.1.val.2.val p.2.val = 0}

def forgetLink (D : Datum) (u : links D) : Matched D := u.val.1

theorem links_closed (D : Datum) : IsClosed (links D) := by
  let : T2Space (RepSpace D) := inferInstanceAs (T2Space (∀ a : D.A,
    Fin (D.dimension (D.target a)) → Fin (D.dimension (D.source a)) → ℂ))
  have hp : Continuous (fun u : Matched D × UnitIntertwiners D => u.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  let F : Matched D × UnitIntertwiners D → (RepSpace D × RepSpace D) × VertexMap D.dimension ℂ :=
    fun u => ((u.1.val.1.val, u.1.val.2.val), u.2.val)
  have hf : Continuous F :=
    ((continuous_subtypeVal.comp hp.fst).prodMk (continuous_subtypeVal.comp hp.snd)).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  have he := (continuous_commutation D.source D.target D.dimension).comp hf
  have h0 : Continuous (fun _ : Matched D × UnitIntertwiners D => (0 : RepSpace D)) :=
    continuous_const
  exact isClosed_eq he h0

theorem forgetLink_quotient (D : Datum) (hz : Nonzero D) :
    Topology.IsQuotientMap (forgetLink D) := by
  let : CompactSpace (UnitIntertwiners D) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h : IsClosedMap (forgetLink D) :=
    (isClosedMap_fst_of_compactSpace.comp (links_closed D).isClosedMap_subtypeVal)
  apply h.isQuotientMap (continuous_fst.comp continuous_subtypeVal)
  intro p
  obtain ⟨v, hv⟩ := positive_vertex D hz
  obtain ⟨f, hf, he⟩ := (orbitRel_iff_unitIntertwiner D.source D.target D.dimension D.weight
    ⟨v, hv.ne'⟩ p.val.1 p.val.2).mp p.property
  exact ⟨⟨(p, ⟨f, Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hf)⟩), he⟩, rfl⟩

theorem link_is_gauge (D : Datum) (u : links D) :
    ∃ g : BasisChanges D, (∀ v, (g v).val = u.val.2.val v) ∧
      basisAction D g u.val.1.val.1.val = u.val.1.val.2.val := by
  let M := u.val.1.val.1
  let N := u.val.1.val.2
  let f := u.val.2.val
  have hf : commutation D.source D.target D.dimension M.val N.val f = 0 := u.property
  have hn : f ≠ 0 := by
    have h : ‖f‖ = 1 := by
      have he := Metric.mem_sphere.mp u.val.2.property
      rwa [dist_zero_right] at he
    intro hz
    rw [hz, norm_zero] at h
    exact zero_ne_one h
  let φ := morphismOfCommutation D.source D.target D.dimension M.val N.val f hf
  have hφ : φ.map ≠ 0 :=
    morphismOfCommutation_nonzero D.source D.target D.dimension M.val N.val f hf hn
  let e := KroneckerFiniteQuiverHom.stableIso M.property N.property φ hφ
  refine ⟨isoGauge D.source D.target D.dimension e, ?_, isoGauge_action _ _ _ e⟩
  intro v
  exact Matrix.toMatrix'_mulVecLin (f v)

theorem continuous_normalization (D : Datum) (α : D.V → ℤ)
    {X : Type} [TopologicalSpace X] (g : X → BasisChanges D)
    (hg : ∀ v, Continuous fun x => (g x v).val) (v : D.V) :
    Continuous (fun x => (normalizeGauge D α (g x) v).val) := by
  have hd (u : D.V) : Continuous (fun x => determinantUnit D.dimension ℂ (g x) u) :=
    Units.isEmbedding_val₀.continuous_iff.mpr (hg u).matrix_det
  have hc : Continuous (fun x => character D.dimension α ℂ (g x)) := by
    change Continuous (fun x => ∏ u, determinantUnit D.dimension ℂ (g x) u ^ α u)
    exact continuous_finsetProd _ fun u _ => (hd u).zpow _
  have he (x : X) : (normalizeGauge D α (g x) v).val =
      (((character D.dimension α ℂ (g x))⁻¹).val) • (g x v).val := by
    unfold normalizeGauge
    rw [Pi.mul_apply, Units.val_mul, scalar_val D, Matrix.smul_mul, Matrix.one_mul]
  simp_rw [he]
  exact (Units.continuous_val.comp hc.inv).smul (hg v)

def transportGauge (D : Datum) (hz : Nonzero D) {α : D.V → ℤ} (hα : degree D α = 1)
    (p : Matched D) : BasisChanges D :=
  Classical.choose (normalized_exists D hz hα p).exists

theorem transportGauge_spec (D : Datum) (hz : Nonzero D) {α : D.V → ℤ} (hα : degree D α = 1)
    (p : Matched D) : basisAction D (transportGauge D hz hα p) p.val.1.val = p.val.2.val ∧
      character D.dimension α ℂ (transportGauge D hz hα p) = 1 :=
  Classical.choose_spec (normalized_exists D hz hα p).exists

theorem transportGauge_continuous (D : Datum) (hz : Nonzero D) {α : D.V → ℤ}
    (hα : degree D α = 1) (v : D.V) :
    Continuous (fun p => (transportGauge D hz hα p v).val) := by
  apply (forgetLink_quotient D hz).continuous_iff.mpr
  choose g hv he using link_is_gauge D
  have hc (w : D.V) : Continuous (fun u => (g u w).val) := by
    simp_rw [hv]
    exact (continuous_apply w).comp (continuous_subtypeVal.comp
      (continuous_snd.comp continuous_subtypeVal))
  apply (continuous_normalization D α g hc v).congr
  intro u
  have ht := transportGauge_spec D hz hα (forgetLink D u)
  have heq : normalizeGauge D α (g u) = transportGauge D hz hα (forgetLink D u) :=
    normalized_unique D hz hα u.val.1.val.1
      (((normalized_action D α (g u) _).trans (he u)).trans ht.1.symm)
      (normalized_character D hα _) ht.2
  exact congrArg (fun k : BasisChanges D => (k v).val) heq

theorem transportGauge_comp (D : Datum) (hz : Nonzero D) {α : D.V → ℤ}
    (hα : degree D α = 1) (M N L : Representatives D)
    (h : orbitRel D.source D.target D.dimension D.weight M N)
    (k : orbitRel D.source D.target D.dimension D.weight N L) :
    transportGauge D hz hα ⟨(M, L), orbitRel_trans _ _ _ _ h k⟩ =
      transportGauge D hz hα ⟨(N, L), k⟩ * transportGauge D hz hα ⟨(M, N), h⟩ := by
  have h1 := transportGauge_spec D hz hα ⟨(M, N), h⟩
  have h2 := transportGauge_spec D hz hα ⟨(N, L), k⟩
  have h3 := transportGauge_spec D hz hα ⟨(M, L), orbitRel_trans _ _ _ _ h k⟩
  apply normalized_unique D hz hα M
  · refine h3.1.trans (Eq.symm ?_)
    unfold basisAction
    rw [gauge_mul]
    exact (congrArg (basisAction D (transportGauge D hz hα ⟨(N, L), k⟩)) h1.1).trans h2.1
  · exact h3.2
  · rw [map_mul, h2.2, h1.2, one_mul]

/-- A single integral twist works for every pair of representatives in every orbit. -/
theorem continuous_transport_exists (D : Datum) (hz : Nonzero D) (hb : Balanced D)
    (hi : Indivisible D) :
    ∃ (α : D.V → ℤ) (T : Matched D → BasisChanges D), degree D α = 1 ∧
      (∀ v, Continuous fun p => (T p v).val) ∧
      ∀ p, basisAction D (T p) p.val.1.val = p.val.2.val ∧
        character D.dimension α ℂ (T p) = 1 := by
  obtain ⟨α, hα⟩ := degree_one D hz hb hi
  exact ⟨α, transportGauge D hz hα, hα, transportGauge_continuous D hz hα,
    transportGauge_spec D hz hα⟩

end KingWalterExperiment
