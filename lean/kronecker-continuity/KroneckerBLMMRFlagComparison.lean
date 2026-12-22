import KroneckerBLMMRFlagBundles
import KroneckerBLMMRFlagCentral
import KroneckerBLMMRFlagFactors
import KroneckerBLMMRFlagInitial
import KroneckerBLMMRFlagLoci
import KroneckerBLMMRFlagLocal
import KroneckerBLMMRFlagTower

/-!
# Primitive coefficient from homology of filtered orbit spaces

Only the topology of explicitly specified quotient spaces enters the
two inputs. No hypothesis mentions a grading count, an Euler jump,
a stability comparison, or a product of wall operators.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerOrdinarySingularEuler KroneckerFiniteCoefficientIntegration

def WallCalculations (m : ℕ) (L : Finset Label) (w : Label → ℚ) : Prop :=
  ∀ c S T, Tied L w c S T → rate T < rate S →
    WallHomology (locus m w c S) (locus m w c T)
      (side m w c (S ∪ T) S) (side m w c (S ∪ T) T)

def centrallyStable (m : ℕ) (L : Finset Label) : Set (Blocks m L L) :=
  { A | KroneckerFiniteQuiverHom.Stable
    (KroneckerCanonicalKroneckerModuli.character (size true L) (size false L))
    (KroneckerReflectionPairModel.toRepresentation (centralPair A)) }

theorem central_locus_eq (m : ℕ) (L : Finset Label) :
    { A : Blocks m L L | CentralStable A } = centrallyStable m L := by
  ext A
  exact central_stable_iff A

def FibreCalculation (m a b : ℕ) (L : Finset Label) : Prop :=
  ∃ Y, FlagTower a (KroneckerPublishedModuli.canonical (datum m b a)) Y ∧
    FlagTower b Y (orbit (centrallyStable m L))

def FlagHomology : Prop :=
  ∀ m a b : ℕ, 3 ≤ m → 0 < a → 0 < b → a.Coprime b →
    ∀ L : Finset Label, size false L = a → size true L = b →
    FibreCalculation m a b L ∧
      ∀ w : Label → ℚ, Decreasing L w → Generic L w → WallCalculations m L w

def values (m : ℕ) (L : Finset Label) (w : Label → ℚ) (x : ℚ) : Vec Label :=
  fun R => if R ∈ family L then orbitEuler (locus m w x R) else 0

variable {m a b : ℕ} {L R : Finset Label} {w : Label → ℚ}

def NumericalWalls (m : ℕ) (L : Finset Label) (w : Label → ℚ) : Prop :=
  ∀ c S T, Tied L w c S T → rate T < rate S →
    LocalLoci m S T (orbitEuler (side m w c (S ∪ T) T)) (orbitEuler (side m w c (S ∪ T) S))
      (orbitEuler (locus m w c S)) (orbitEuler (locus m w c T))

theorem wall_law_of_regular (hg : Generic L w)
    (h : ∀ x c y S T, x < c → c < y → x ∉ times L w → y ∉ times L w →
      Clear L w x c → Clear L w c y → Tied L w c S T → rate T < rate S →
      LocalLoci m S T (orbitEuler (side m w c (S ∪ T) T)) (orbitEuler (side m w c (S ∪ T) S))
        (orbitEuler (locus m w c S)) (orbitEuler (locus m w c T))) :
    ChamberLaw m L w (values m L w) := by
  constructor
  · intro x y hxy hx hy hc
    funext R
    unfold values
    by_cases hr : R ∈ family L
    · rw [locus_eq m (same_tests_clear hg hx hy hxy hc (mem_family.mp hr).1)]
    · rw [ite_eq_right hr, ite_eq_right hr]
  · intro x c y S T hxc hcy hx hy h₁ h₂ ht hr
    constructor
    · intro R hn
      unfold values
      by_cases hR : R ∈ family L
      · rw [locus_eq m (same_tests_across hg hx hy hxc hcy h₁ h₂ ht (mem_family.mp hR).1 hn)]
      · rw [ite_eq_right hR, ite_eq_right hR]
    · have hst : S ∪ T ∈ family L := by
        obtain ⟨hs, hne⟩ := mem_family.mp ht.1
        exact mem_family.mpr ⟨Finset.union_subset hs (mem_family.mp ht.2.1).1,
          hne.mono Finset.subset_union_left⟩
      obtain ⟨eS,eT⟩ := factor_loci m hg hx hxc h₁ ht
      obtain ⟨ex,ey⟩ := adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht hr
      simp only [values, ite_eq_left hst, ite_eq_left ht.1, ite_eq_left ht.2.1, ex, ey, eS, eT]
      exact h x c y S T hxc hcy hx hy h₁ h₂ ht hr

theorem wall_law_of_loci (hg : Generic L w) (h : NumericalWalls m L w) :
    ChamberLaw m L w (values m L w) := by
  exact wall_law_of_regular hg (fun _ c _ S T _ _ _ _ _ _ ht hr => h c S T ht hr)

theorem wall_law (hw : Decreasing L w) (hg : Generic L w) (h : WallCalculations m L w) :
    ChamberLaw m L w (values m L w) := by
  exact wall_law_of_loci hg (fun c S T ht hr => (h c S T ht hr).local_loci hw ht)

theorem FibreCalculation.euler (G : Geometry) (h : FibreCalculation m a b L) :
    orbitEuler { A : Blocks m L L | CentralStable A } =
      (a.factorial : ℤ) * (b.factorial : ℤ) * G.euler (datum m b a) := by
  obtain ⟨Y,h₁,h₂⟩ := h
  rw [central_locus_eq, orbitEuler_of_admissible h₂.target, ← G.euler_comparison]
  exact flag_fibre_euler h₁ h₂ (G.canonicalAdmissible _)

theorem local_values_of_law (G : Geometry) (ha : 0 < a) (hc : a.Coprime b)
    (h₁ : size false L = a) (h₂ : size true L = b) (hw : Decreasing L w) (hg : Generic L w)
    (hF : orbitEuler { A : Blocks m L L | CentralStable A } =
      (a.factorial : ℤ) * (b.factorial : ℤ) * G.euler (datum m b a))
    (hW : ChamberLaw m L w (values m L w)) :
    Nonempty (LocalValues m a b (G.euler (datum m b a)) L w) := by
  obtain ⟨u,v,_,_,_,hu,hv⟩ := extremes (times L w) 0 0
  refine ⟨⟨values m L w, hW, ⟨u,?_⟩, ⟨v,?_⟩⟩⟩
  · intro x hx R hr hne
    have hstart := initial_locus m hw hg (fun c ht => hx.trans (hu c ht)) hr hne
    rw [values, ite_eq_left (mem_family.mpr ⟨hr,hne⟩), hstart]
    by_cases h : R.card = 1
    · rw [ite_eq_left h, ite_eq_left h, orbitEuler_singleton m h]
    · rw [ite_eq_right h, ite_eq_right h, orbitEuler_empty]
  · intro y hy
    have hL : L ∈ family L := by
      refine mem_family.mpr ⟨fun _ h => h, Finset.card_pos.mp ?_⟩
      rw [card_eq_sizes, h₁, h₂]
      omega
    have hc' : (size false L).Coprime (size true L) := by rw [h₁,h₂]; exact hc
    rw [values, ite_eq_left hL, final_locus m hg (fun c ht => (hv c ht).trans hy) hc']
    exact hF

theorem local_values_of_homology (G : Geometry) (ha : 0 < a) (hc : a.Coprime b)
    (h₁ : size false L = a) (h₂ : size true L = b) (hw : Decreasing L w) (hg : Generic L w)
    (hF : FibreCalculation m a b L) (hW : WallCalculations m L w) :
    Nonempty (LocalValues m a b (G.euler (datum m b a)) L w) := by
  exact local_values_of_law G ha hc h₁ h₂ hw hg (hF.euler G) (wall_law hw hg hW)

theorem primitive_of_local_values (G : Geometry) {l k : List Label}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h₁ : size false L = a) (h₂ : size true L = b)
    (hl : Arm false L l) (hk : Arm true L k) (hw : Decreasing L w) (hg : Generic L w)
    (V : LocalValues m a b (G.euler (datum m b a)) L w) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  obtain ⟨r,s,hr,hs,hd⟩ := strict_frame ha hb hc
  obtain ⟨D⟩ := wall_data_of_values ha hr (r := r) (s := s) hd h₁ h₂ hl hk hw hg V
  have hx : G.euler (datum m b a) = G.euler (datum m a b) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m b a _ _
  rw [coefficient_eq_computed hm ha hb hc hr hs hd, computed_of_wall_data ha hr hs hd D, hx]
  simp

/-- One support and one generic choice of weights suffice at a fixed
dimension. The coordinates in the conclusion are in source-sink order. -/
theorem primitive_coefficient_at (G : Geometry) {l k : List Label}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h₁ : size false L = a) (h₂ : size true L = b)
    (hl : Arm false L l) (hk : Arm true L k) (hw : Decreasing L w) (hg : Generic L w)
    (hF : FibreCalculation m a b L) (hW : WallCalculations m L w) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  obtain ⟨V⟩ := local_values_of_homology G ha hc h₁ h₂ hw hg hF hW
  exact primitive_of_local_values G hm ha hb hc h₁ h₂ hl hk hw hg V

theorem local_geometry_of_homology (G : Geometry) (H : FlagHomology) : LocalGeometry G := by
  intro m a b hm ha hb hc L h₁ h₂ w hw hg
  obtain ⟨hF,hW⟩ := H m a b hm ha hb hc L h₁ h₂
  exact local_values_of_homology G ha hc h₁ h₂ hw hg hF (hW w hw hg)

theorem euler_comparison_of_homology (G : Geometry) (h : FlagHomology) :
    EulerComparison G :=
  euler_comparison_of_flags G (flag_geometry_of_local G (local_geometry_of_homology G h))

theorem finite_enumeration_of_homology (G : Geometry) (h : FlagHomology) :
    Nonempty (FiniteEnumeration G) :=
  finite_enumeration_of_local G (local_geometry_of_homology G h)

end BLMMRPrimitive.Flags
end
