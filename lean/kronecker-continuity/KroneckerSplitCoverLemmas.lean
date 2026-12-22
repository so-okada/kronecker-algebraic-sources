import KroneckerManuscriptBipartiteStability
import KroneckerStableCoverIndexFinite
import KroneckerManuscriptFixedLocalization

/-! Lemma 7.78 (`lem:cover-stability`, p. 160) proves the weight formula and connectedness of stable support.
Neither statement requires `a ≥ 100000 * k`. Lemma 7.81 (`lem:cover-localization`, p. 165) bounds the number of
constructed support classes; its construction uses `100000 ≤ x`, where
`a = (n + 2) * x` and `k = n + 2`. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerSplitCoverLemmas
open KroneckerManuscriptBipartiteStability

/-- Lemma 7.78 (`lem:cover-stability`, p. 160), Claims 1(a) and 1(b), with the source and sink totals written explicitly. -/
theorem cover_weights (a k u v : ℕ) :
    positiveWeight a (a+k) a (a+k)=0 ∧
    positiveWeight a (a+k) u v=(a : ℤ)*v-(a+k : ℕ)*u ∧
    (0 < positiveWeight a (a+k) u v ↔ (a+k)*u < a*v) := by
  refine ⟨?_,rfl,positiveWeight_pos_iff a (a+k) u v⟩
  unfold positiveWeight
  ring

open KroneckerReducedColorWords KroneckerCoverSupportRadius
open KroneckerStableCoverIndexFinite KroneckerFiniteQuiverHom

/-- Lemma 7.78 (`lem:cover-stability`, p. 160), Claim 2 in the connected word-cover model. -/
theorem connected_support (d : Word →₀ ℕ) (R : CoverRepresentation d)
    (θ : SupportVertex d → ℤ) (hR : Stable θ R) :
    (supportGraph d).Preconnected :=
  stable_cover_support_preconnected d R θ hR

open KroneckerManuscriptFixedCoverCount KroneckerOrdinarySingularEuler
open KroneckerScopedModuli KroneckerScopedWeistApplication
open KroneckerWeistStableIndexEquivalence
open scoped BigOperators

/-- Lemma 7.79 (`lem:cover-localization-sum`, p. 161), Claim 2: only finitely many cover classes admit stable representations.
Positive source dimension suffices; no quantitative lower bound on `a` is used. -/
@[instance_reducible] def stableCoverFintype (a k : ℕ) (ha : 0 < a) :
    Fintype (SourceIndex a (a+k)) := by
  letI := sourceIndex_finite a (a+k) ha
  exact Fintype.ofFinite _

/-- Lemma 7.79 (`lem:cover-localization-sum`, p. 161), Claim 1 in the canonical word-cover model, with empty summands omitted.
`G` and `W` are the existing general geometry and published localization inputs. -/
theorem localization_sum (G : Geometry) (W : Weist G) (a k : ℕ) (ha : 0 < a) :
    letI := stableCoverFintype a k ha
    ordinaryEuler (KroneckerCanonicalKroneckerModuli.space 3 a (a+k))
      (baseAdmissible G a (a+k)) =
      ∑ q : SourceIndex a (a+k),
        ordinaryEuler (KroneckerWeistIndexedSpaces.space a (a+k) q)
          (coverAdmissible G a (a+k) q) := by
  let := stableCoverFintype a k ha
  change ordinaryEuler (canonical (KroneckerWeistApplicationGates.base a (a+k))) _ = _
  rw [G.euler_comparison, finite_localization G W a (a+k) ha]
  apply Finset.sum_congr rfl
  intro q _
  exact (G.euler_comparison (KroneckerPublishedModuli.coverDatum
    (KroneckerWeistApplicationGates.base a (a+k))
    (KroneckerWeistIndexedSpaces.representative a (a+k) q).1)).symm

/-- Lemma 7.80 (`lem:cover-positive-euler`, p. 165): every nonempty cover-moduli summand has Euler characteristic at least one.
Membership in `SourceIndex` includes existence of a stable representation. -/
theorem cover_euler_ge_one (G : Geometry) (W : Weist G) (a k : ℕ)
    (hc : a.Coprime k) (q : SourceIndex a (a+k)) :
    1 ≤ ordinaryEuler (KroneckerWeistIndexedSpaces.space a (a+k) q)
      (coverAdmissible G a (a+k) q) := by
  have hcop : a.Coprime (a+k) := by
    exact Nat.coprime_self_add_right.mpr hc
  exact cover_positive G W a (a+k) hcop q

/-- Lemma 7.81 (`lem:cover-localization`, p. 165): the numerical dimension bound is used for the counted family. -/
theorem localization_bound {n a : ℕ} {x : ℝ} (hx : 100000 ≤ x)
    (ha : ((n : ℝ)+2)*x=a) (hc : a.Coprime (n+2)) :
    ((coverClasses hx ha).card : ℤ) ≤
      ordinaryEuler (KroneckerCanonicalKroneckerModuli.space 3 a (a+n+2))
        (baseAdmissible KroneckerReadableMain.geometry a (a+n+2)) :=
  fixed_cover_localization_manuscript hx ha hc

end KroneckerSplitCoverLemmas

#print axioms KroneckerSplitCoverLemmas.cover_weights
#print axioms KroneckerSplitCoverLemmas.connected_support
#print axioms KroneckerSplitCoverLemmas.localization_bound
