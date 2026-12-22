import KroneckerReinekeAnalyticCharts
import KroneckerReinekeSeparatedProjection
import KroneckerCitedGeometry

/-! Supplementary comparison for Theorem 1.1. The stable image in the complex
points of the semi-invariant Proj has the subspace topology from analytic charts.

For positive coprime Kronecker dimensions, the projection onto this image
is an open quotient map with orbit fibres, even when the stable locus is empty.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerStableOrbitEuler
open KroneckerRingQuiverFamilies KroneckerAllMPublishedDatum
open KroneckerOrdinarySingularEuler Topology Set

variable {D : Datum}

theorem invariant (vis : ∀ M : Matrices D, Visible M) :
    Invariant (projection vis) := by
  intro M g
  apply Subtype.ext
  apply Subtype.ext
  apply point_ext
  intro i f
  change value (D := D) f.poly (gauge D.source D.target D.dimension g M.val) = 0 ↔
    value (D := D) f.poly M.val = 0
  rw [f.law, mul_eq_zero, or_iff_right (factor (D := D) g i).ne_zero]

theorem fibers (vis : ∀ M : Matrices D, Visible M) (sep : HomogeneousSeparation D)
    (M N : Matrices D) :
    projection vis M = projection vis N ↔ orbitRel D.source D.target D.dimension D.weight M N := by
  constructor
  · intro e
    by_contra h
    obtain ⟨n,_,f,hM,hN⟩ := sep M N h
    have he : point M (vis M) = point N (vis N) :=
      congrArg (fun x : complexLocus D => x.val) (congrArg Subtype.val e)
    have hn : homogeneous f ∈ (point N (vis N)).asHomogeneousIdeal :=
      (vanishes N _ (homogeneous_mem f)).mpr (by rwa [eval_form])
    rw [← he] at hn
    exact hM (by simpa only [eval_form] using (vanishes M _ (homogeneous_mem f)).mp hn)
  · rintro ⟨g,hg⟩
    have e : KroneckerGaugeStableHomeomorphism.homeomorph
        D.source D.target D.dimension D.weight g M = N := Subtype.ext hg
    exact (invariant vis M g).symm.trans (congrArg _ e)

def stableTest (r : Ratio D) (W : Set ℂ) : Set (stableSpace D) :=
  {x | underlying x ∈ chart r W}

theorem open_test (r : Ratio D) (W : Set ℂ) (hW : IsOpen W) :
    IsOpen (stableTest r W) :=
  (chart_open r W hW).preimage continuous_subtypeVal

theorem hausdorff (vis : ∀ M : Matrices D, Visible M) (sep : Separates D) :
    T2Space (stableSpace D) := by
  constructor
  intro x y hxy
  obtain ⟨M,rfl⟩ := onto vis x
  obtain ⟨N,rfl⟩ := onto vis y
  have hne : ¬ orbitRel D.source D.target D.dimension D.weight M N := by
    rintro ⟨g,hg⟩
    have e : KroneckerGaugeStableHomeomorphism.homeomorph
        D.source D.target D.dimension D.weight g M = N := Subtype.ext hg
    exact hxy ((invariant vis M g).symm.trans (congrArg _ e))
  obtain ⟨r,hM,hN,hr⟩ := sep M N hne
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hr
  refine ⟨stableTest r U,stableTest r V,open_test _ _ hU,open_test _ _ hV,
    (eval_chart M (vis M) r U).mpr ⟨_,hu,hM,rfl⟩,
    (eval_chart N (vis N) r V).mpr ⟨_,hv,hN,rfl⟩,?_⟩
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨L,rfl⟩ := onto vis z
  obtain ⟨u,h1,h2⟩ := (eval_chart L (vis L) r U).mp hz
  obtain ⟨v,h3,h4⟩ := (eval_chart L (vis L) r V).mp hz'
  exact Set.disjoint_left.mp hd h1 ((unique_value (y := project L) h2 h4).symm ▸ h3)

variable {m a b : ℕ}

theorem visible (ha : 0 < a) (hb : 0 < b) (M : Matrices (datum m a b)) : Visible M :=
  ⟨Block.degree a, Nat.succ_pos _, nonvanishing ha hb M⟩

/-- Section 2.1. The stable projection is a quotient map with orbit fibres. -/
def presentation (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    Presentation (datum m a b) (stableSpace (datum m a b)) where
  project := projection (visible ha hb)
  quotient := by
    let vis := visible (m := m) ha hb
    let : T2Space (stableSpace (datum m a b)) := hausdorff vis (separates m ha hb)
    exact compact_quotient (acyclic m a b) (balanced m a b) (indivisible m a b hc)
      (continuous_projection vis) (invariant vis) (onto vis)
  fibers := fibers _ (homogeneous_separation m ha hb)

/-- Every positive coprime Kronecker dimension pair, including empty stable loci. -/
theorem analytic_projection (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    IsOpenQuotientMap (projection (visible (m := m) ha hb)) ∧
      ∀ M N : Matrices (datum m a b), projection (visible ha hb) M = projection (visible ha hb) N ↔
        ∃ g : Gauge (datum m a b).dimension ℂ,
          gauge (datum m a b).source (datum m a b).target (datum m a b).dimension g M.val =
            N.val := by
  let Q := presentation m ha hb hc
  exact ⟨⟨onto _,continuous_projection _,Reineke.presentation_open _ Q⟩,Q.fibers⟩

/-- Supplement to Theorem 1.1. The orbit quotient is canonically homeomorphic to the stable image. -/
def comparison (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    canonical (datum m a b) ≃ₜ stableSpace (datum m a b) :=
  (presentation m ha hb hc).comparison

/-- Supplement to Theorem 1.1. The orbit quotient and the stable image give the same E_m(a,b). -/
theorem euler_comparison (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ h : Admissible (stableSpace (datum m a b)),
      ordinaryEuler (canonical (datum m a b)) (KroneckerCitedGeometry.canonicalFinite (datum m a b)) =
        ordinaryEuler (stableSpace (datum m a b)) h :=
  ⟨KroneckerCitedGeometry.admissible_of_presentation (presentation m ha hb hc),
    KroneckerHomologyHomeomorphism.euler_eq (presentation m ha hb hc).comparison _ _⟩

end Reineke.King
