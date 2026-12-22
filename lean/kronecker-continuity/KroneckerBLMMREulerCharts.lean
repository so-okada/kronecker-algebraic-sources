import KroneckerBLMMRFundamental
import KroneckerBLMMREulerWall
import KroneckerBLMMRFlagEmptyFactors
import KroneckerBLMMRFlagNeighbourhood
import KroneckerBLMMREulerPropagation
import KroneckerBLMMREulerTrivial

/-!
# Finite enumeration from geometric charts on the fundamental region

Only one labelled problem at each coprime dimension in the indicated
region enters the hypothesis. It involves finite open covers and
topological identifications of the explicit orbit spaces.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerFiniteCoefficientIntegration KingWalterExperiment KroneckerOrdinarySingularEuler

def FinalCharts (m a b : ℕ) (L : Finset Label) : Prop :=
  ∃ Y, ProjectiveTower a (KroneckerPublishedModuli.canonical (datum m b a)) Y ∧
    ProjectiveTower b Y (orbit (centrallyStable m L))

def CrossingCharts (m : ℕ) (L : Finset Label) (w : Label → ℚ) : Prop :=
  ∀ c S T, Tied L w c S T → rate T < rate S →
    (locus m w c S).Nonempty → (locus m w c T).Nonempty →
    let X := side m w c (S ∪ T) S
    let Y := side m w c (S ∪ T) T
    BundleCharts (locus m w c S) (locus m w c T)
      (nonsplit m w c (S ∪ T) T) (nonsplit m w c (S ∪ T) S)
      (Neighbourhood X (X ∩ Y) ∧ Neighbourhood Y (X ∩ Y))

theorem CrossingCharts.step (G : Geometry) {m : ℕ} {L : Finset Label} {w : Label → ℚ}
    (hw : Decreasing L w) (hg : Generic L w) (h : CrossingCharts m L w)
    {x c y : ℚ} {S T : Finset Label} (hxc : x < c) (hcy : c < y)
    (hx : x ∉ times L w) (hy : y ∉ times L w) (h₁ : Clear L w x c) (h₂ : Clear L w c y)
    (ht : Tied L w c S T) (hr : rate T < rate S) (hu : ChamberFinite m L w x) :
    Admissible (orbit (side m w c (S ∪ T) S)) ∧
    LocalLoci m S T (orbitEuler (side m w c (S ∪ T) T)) (orbitEuler (side m w c (S ∪ T) S))
      (orbitEuler (locus m w c S)) (orbitEuler (locus m w c T)) := by
  have hst : S ∪ T ∈ family L := by
    obtain ⟨hs, hne⟩ := mem_family.mp ht.1
    exact mem_family.mpr ⟨Finset.union_subset hs (mem_family.mp ht.2.1).1,
      hne.mono Finset.subset_union_left⟩
  have hv := hu T ht.2.1
  have hY := hu _ hst
  rw [(factor_loci m hg hx hxc h₁ ht).2] at hv
  rw [(adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht hr).1] at hY
  refine WallCharts.local_loci G hw ht ?_ hv hY
  unfold WallCharts
  rw [changed_eq_nonsplit m hw hg ht, opposite_eq_nonsplit m hw hg ht]
  by_cases hn : (locus m w c S).Nonempty ∧ (locus m w c T).Nonempty
  · obtain ⟨A,hA,C,hC,u,p,n,ha,hb⟩ := h c S T ht hr hn.1 hn.2
    exact Or.inr ⟨A,hA,C,hC,u,p,n,wall_tubes hw hg ht hr _ _ rfl rfl ha hb⟩
  · refine Or.inl ⟨?_,empty_nonsplit_of_factor ht hn⟩
    by_cases hs : (locus m w c S).Nonempty
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp (fun hT => hn ⟨hs,hT⟩))
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hs)

theorem CrossingCharts.finite (G : Geometry) {m : ℕ} {L : Finset Label} {w : Label → ℚ}
    (hw : Decreasing L w) (hg : Generic L w) (h : CrossingCharts m L w)
    {x : ℚ} (hx : x ∉ times L w) : ChamberFinite m L w x := by
  refine chamber_finite hw hg ?_ hx
  intro u c v S T huc hcv hu hv h₁ h₂ ht hr hf
  exact (h.step G hw hg huc hcv hu hv h₁ h₂ ht hr hf).1

theorem CrossingCharts.law (G : Geometry) {m : ℕ} {L : Finset Label} {w : Label → ℚ}
    (hw : Decreasing L w) (hg : Generic L w) (h : CrossingCharts m L w) :
    ChamberLaw m L w (values m L w) := by
  apply wall_law_of_regular hg
  intro x c y S T hxc hcy hx hy h₁ h₂ ht hr
  exact (h.step G hw hg hxc hcy hx hy h₁ h₂ ht hr (h.finite G hw hg hx)).2

def ChartsAt (m a b : ℕ) : Prop :=
  ∃ (L : Finset Label) (l k : List Label) (w : Label → ℚ),
    size false L = a ∧ size true L = b ∧ Arm false L l ∧ Arm true L k ∧
    Decreasing L w ∧ Generic L w ∧ FinalCharts m a b L ∧ CrossingCharts m L w

def FundamentalCharts : Prop :=
  ∀ m a b : ℕ, 3 ≤ m → 2 ≤ a → a < b → a.Coprime b → 2*b ≤ m*a → ChartsAt m a b

theorem FinalCharts.euler (G : Geometry) {m a b : ℕ} {L : Finset Label}
    (h : FinalCharts m a b L) :
    orbitEuler { A : Blocks m L L | CentralStable A } =
      (a.factorial : ℤ) * (b.factorial : ℤ) * G.euler (datum m b a) := by
  obtain ⟨Y,h₁,h₂⟩ := h
  have hx : HasEuler (KroneckerPublishedModuli.canonical (datum m b a)) (G.euler (datum m b a)) :=
    ⟨G.canonicalAdmissible _,G.euler_comparison _⟩
  rw [central_locus_eq,orbitEuler_of_hasEuler (h₂.euler G (h₁.euler G hx))]
  ring

theorem primitive_of_charts_at (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (h : ChartsAt m a b) : Compared G m a b := by
  obtain ⟨L,l,k,w,h₁,h₂,hl,hk,hw,hg,hF,hW⟩ := h
  have hlaw := hW.law G hw hg
  obtain ⟨V⟩ := local_values_of_law G ha hc h₁ h₂ hw hg (hF.euler G) hlaw
  exact primitive_of_local_values G hm ha hb hc h₁ h₂ hl hk hw hg V

theorem primitive_of_charts (G : Geometry) (H : FundamentalCharts) {m a b : ℕ}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  refine compared_of_core G hm (fun _ => True) ?_ a b ha hb hc trivial
  intro u v hu huv hc' hd _
  exact primitive_of_charts_at G hm (by omega) (by omega) hc' (H m u v hm hu huv hc' hd)

theorem finite_enumeration_of_charts (G : Geometry) (H : FundamentalCharts) :
    Nonempty (FiniteEnumeration G) := by
  apply finite_enumeration_of_comparison
  intro m a b r s hm ha hb hc hr hs hd
  have he := primitive_of_charts G H hm ha hb hc
  have hx : G.euler (datum m a b) = G.euler (datum m b a) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m a b _ _
  rw [coefficient_eq_computed hm ha hb hc hr hs hd, hx] at he
  exact_mod_cast he

end BLMMRPrimitive.Flags
end
