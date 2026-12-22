import KroneckerCitedGeometry
import KroneckerSchofieldNonemptiness
import KroneckerFiniteCoefficientIntegration
import KroneckerPublishedInputBoundary
import KroneckerScopedDeleteMainAssembly

/-! Theorem 1.1 for the canonical stable orbit quotient.

For dimension `(a,b)`, `a` is the dimension at the source and `b` at the target.
The canonical model has `m` arrows from vertex `0` to vertex `1`.

1. The stable quotient realization theorem supplies finite rational homology.
2. The stable matrix construction gives nonemptiness and slope approximability.
3. Frame independence and the primitive coefficient give finite enumeration.
   This yields the adjacent formula. Localization and positivity enter the growth estimates.
4. Joint limits and slope approximability give continuity and nonnegativity.

The combined declaration `theorem_1_1` includes the limit conclusion, Euler
positivity, and the nonemptiness criterion. The quantitative upper bound is
a separate corollary. The primitive proof uses ordinary Euler additivity
at the flag walls and the two partial flag towers. It requires no
all-orders identification of the counting series.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerReadableMain
open KroneckerScopedModuli KroneckerScopedCanonicalPublishedEuler
open KroneckerManuscriptTarget KroneckerLogic
open KroneckerScopedActualFrameApplication KroneckerScopedPublishedAdjacent

abbrev geometry := KroneckerCitedGeometry.geometry

/-- The canonical family in Theorem 1.1 is independent of the proof of finite homology. -/
theorem canonical_family_eq (G G' : Geometry) : family G = family G' := rfl

theorem localization : Weist geometry :=
  KroneckerPublishedInputBoundary.localizationAndPositivity geometry

theorem adjacent : Formula geometry := KroneckerPublishedInputBoundary.adjacent geometry

def counting : Application geometry :=
  KroneckerFiniteCoefficientIntegration.application geometry
    (Classical.choice (KroneckerFiniteCoefficientIntegration.finite_enumeration geometry))
/-- Equation (1.3). The arithmetic description of the canonical dimension domain. -/
theorem nonempty_domain : NonemptyDomain (family geometry) :=
  KroneckerSchofieldNonemptiness.nonempty_domain (finiteHomology geometry)
/-- Lemma 6.8. Every slope in the interval is approachable by admissible dimension pairs. -/
theorem slope_approximable : SlopeApproximable (family geometry) :=
  KroneckerSchofieldNonemptiness.slope_approximable (finiteHomology geometry)

/-- Theorem 1.1. Continuity and the joint limit for a fixed m ≥ 3. The stable orbit family supplies
admissible dimensions approaching every slope in the closed interval. -/
theorem main (m : ℕ) (hm : 3 ≤ m) : MainConclusion (family geometry) m := by
  let F := KroneckerScopedDeleteMainAssembly.profile geometry localization adjacent counting m hm
  have hj := KroneckerScopedDeleteMainAssembly.joint geometry localization adjacent counting m hm
  have hd := slope_approximable m hm
  refine ⟨F, continuousOn_of_jointLimits _ _ _ hj hd,
    KroneckerScopedDeleteMainAssembly.lower geometry localization adjacent counting m hm,
    KroneckerScopedDeleteMainAssembly.upper geometry localization adjacent counting m hm,
    KroneckerScopedDeleteMainAssembly.positive geometry localization adjacent counting m hm, ?_⟩
  intro r hr
  have hb := KroneckerLimitEnvelopeWithError.limit_bounds (family geometry) m
    (KroneckerScopedActualUniformError.error geometry m)
    (KroneckerScopedActualFiniteEnvelope.finite_envelope geometry counting m hm)
    r (F r) (hd r hr) (hj r hr)
  exact ⟨hb.1, hj r hr⟩

/-- The limit and continuity conclusion of Theorem 1.1. The combined
statement is `theorem_1_1`; the quantitative upper bound is
`KroneckerManuscriptCorollaries.profile_entropy_envelope`. -/
theorem semantic_main : AllMConclusion (family geometry) := main

/-- Theorem 1.1. The Euler characteristics in (1.2) are positive by the King–Walter argument. -/
theorem positive_euler : PositiveEuler (family geometry) := by
  intro m _ a b h
  apply lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1)
  rw [KroneckerScopedCanonicalPublishedEuler.euler_comparison]
  exact KroneckerPublishedInputBoundary.king_walter_positive geometry
    (KroneckerAllMPublishedDatum.datum m a b)
    (KroneckerAllMPublishedDatum.acyclic m a b)
    (KroneckerAllMPublishedDatum.nonzero_of_source m a b h.1)
    (KroneckerAllMPublishedDatum.balanced m a b)
    (KroneckerAllMPublishedDatum.indivisible m a b h.2.2.1)
    (published_nonempty geometry m a b h.2.2.2)

theorem semantic_properties :
    NonemptyDomain (family geometry) ∧ SlopeApproximable (family geometry) ∧
      PositiveEuler (family geometry) :=
  ⟨nonempty_domain, slope_approximable, positive_euler⟩

/-- Theorem 1.1 (`thm:main`, p. 1), together with two additional results,
Euler positivity on the allowed domain and the nonemptiness criterion. -/
theorem theorem_1_1 :
    AllMConclusion (family geometry) ∧
      PositiveEuler (family geometry) ∧ NonemptyDomain (family geometry) :=
  ⟨semantic_main, semantic_properties.2.2, semantic_properties.1⟩

theorem actual_space (m a b : ℕ) :
    (family geometry).space m a b = KroneckerCanonicalKroneckerModuli.space m a b := rfl


/-- Supplementary transfer of Theorem 1.1 to a family with stable quotient presentations
at positive coprime dimensions for m ≥ 3. KroneckerAnalyticMain.lean uses
`Reineke.King.family_presentations` for homogeneous primes and
`Reineke.ProjPoints.family_presentations` for complex scheme morphisms. -/
theorem theorem_1_1_of_presentation (M : ModuliFamily)
    (h : ∀ m, 3 ≤ m → ∀ a b, 0 < a → 0 < b → Nat.Coprime a b →
      Nonempty (KroneckerPublishedModuli.Presentation
        (KroneckerAllMPublishedDatum.datum m a b) (M.space m a b))) :
    AllMConclusion M ∧ PositiveEuler M ∧ NonemptyDomain M := by
  have compare (m : ℕ) (hm : 3 ≤ m) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hc : Nat.Coprime a b) :
      (Nonempty (M.space m a b) ↔ Nonempty ((family geometry).space m a b)) ∧
      euler M m a b = euler (family geometry) m a b := by
    obtain ⟨p⟩ := h m hm a b ha hb hc
    let R : KroneckerScopedRealization.Realization (KroneckerAllMPublishedDatum.datum m a b) :=
      ⟨M.space m a b,p,M.finiteHomology m a b⟩
    exact ⟨⟨fun u => u.map R.comparison.symm,fun u => u.map R.comparison⟩,R.euler_comparison.symm⟩
  have allowed (m : ℕ) (hm : 3 ≤ m) (a b : ℕ) (u : Allowed M m a b) :
      Allowed (family geometry) m a b ∧ euler M m a b = euler (family geometry) m a b := by
    obtain ⟨ha,hb,hc,hn⟩ := u
    obtain ⟨he,hw⟩ := compare m hm a b ha hb hc
    exact ⟨⟨ha,hb,hc,he.mp hn⟩,hw⟩
  obtain ⟨lim,pos,dom⟩ := theorem_1_1
  refine ⟨?_,?_,?_⟩
  · intro m hm
    obtain ⟨F,hF,hl,hu,hp,hj⟩ := lim m hm
    refine ⟨F,hF,hl,hu,hp,fun r hr => ⟨(hj r hr).1,?_⟩⟩
    intro ε hε
    obtain ⟨δ,hδ,N,hn⟩ := (hj r hr).2 ε hε
    refine ⟨δ,hδ,N,?_⟩
    intro x hx hs
    obtain ⟨ha,he⟩ := allowed m hm _ _ x.property
    let y : Dimension (family geometry) m := ⟨x.val,ha⟩
    have hv : value x = value y := by
      unfold value
      rw [he]
    rw [hv]
    exact hn y hx hs
  · intro m hm a b u
    obtain ⟨ha,he⟩ := allowed m hm a b u
    rw [he]
    exact pos m hm a b ha
  · intro m hm a b ha hb hc
    exact (compare m hm a b ha hb hc).1.trans (dom m hm a b ha hb hc)

end KroneckerReadableMain
#print axioms KroneckerReadableMain.canonical_family_eq
#print axioms KroneckerReadableMain.main
#print axioms KroneckerReadableMain.semantic_main
#print axioms KroneckerReadableMain.semantic_properties
#print axioms KroneckerReadableMain.theorem_1_1
#print axioms KroneckerReadableMain.actual_space
#print axioms KroneckerReadableMain.theorem_1_1_of_presentation
