import KingWalterMixedModel
import KingWalterVirtualCoefficient
import KingWalterLocalModel

/-! Any functorial characteristic series on complex bundle cores gives
a one-sided extension of each virtual coefficient of the diagonal complex.
This file does not supply Chern classes or a diagonal class formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace KingWalterExperiment
open CategoryTheory KroneckerScopedModuli KroneckerApplicationScope KroneckerOrdinarySingularEuler

abbrev BundleSeries := ∀ (X : TopCat.{0}) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {ι : Type}, VectorBundleCore ℂ X E ι → ℕ → TotalDual X

def naturalSeries (c : BundleSeries) : Prop :=
  ∀ {X Z : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι κ : Type} (q : X ⟶ Z) (A : VectorBundleCore ℂ X E ι) (B : VectorBundleCore ℂ Z E κ),
    hasFiberComparison q A B → ∀ k, pullDual q (c Z B k) = c X A k

abbrev DualMultiplication := ∀ X : TopCat.{0}, DualProduct X

def naturalProduct (p : DualMultiplication) : Prop :=
  ∀ {X Z : TopCat.{0}} (q : X ⟶ Z) (a b : TotalDual Z),
    pullDual q (p Z a b) = p X (pullDual q a) (pullDual q b)

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
    {α : D.V → ℤ} (hα : degree D α = 1)

def complexCoefficient (c : BundleSeries) (p : DualMultiplication) :
    ℕ → TotalDual (squareSpace Y) :=
  virtualCoefficient (p (squareSpace Y))
    (c (squareSpace Y) (vertexHomBundle D hz P hα))
    (c (squareSpace Y) (arrowHomBundle D hz P hα))

theorem extend_coefficients [T2Space Y] (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) :
    ∃ n : ℕ, ∃ j : Y ⟶ vertexBase D n, evenDual (vertexBase D n) = ⊤ ∧
      ∀ c : BundleSeries, naturalSeries c → ∀ p : DualMultiplication, naturalProduct p →
        ∀ k, complexCoefficient D hz P hα c p k ∈ LinearMap.range (pullDual (mixedMap j)) := by
  obtain ⟨n,j,he,hs,ht⟩ := mixed_model D P ha hb hi hα hz
  refine ⟨n,j,he,?_⟩
  intro c hc p hp k
  let Z := mixedSpace (vertexBase D n) Y
  let A := mixedBundle D hz P hα n id id
  let B := mixedBundle D hz P hα n D.source D.target
  refine ⟨virtualCoefficient (p Z) (c Z A) (c Z B) k,?_⟩
  exact virtualCoefficient_pull (mixedMap j) _ _ (hp _) _ _ _ _
    (hc (mixedMap j) _ A hs) (hc (mixedMap j) _ B ht) k

/-- The calculation with an abstract characteristic series isolates the two
diagonal identities and the compatibility of integration with pullback. -/
theorem odd_of_characteristic_series [T2Space Y] (ha : Acyclic D) (hb : Balanced D)
    (hi : Indivisible D) (hy : Admissible Y) (c : BundleSeries) (hc : naturalSeries c)
    (p : DualMultiplication) (hp : naturalProduct p)
    (push : TotalDual (squareSpace Y) →ₗ[ℚ] TotalDual Y)
    (integrate : ∀ n, TotalDual (mixedSpace (vertexBase D n) Y) →ₗ[ℚ] TotalDual (vertexBase D n))
    (hbase : ∀ n (j : Y ⟶ vertexBase D n) z,
      pullDual j (integrate n z) = push (pullDual (mixedMap j) z))
    (hproj : ∀ z a, push (p (squareSpace Y) z (pullDual (firstMap Y) a)) = p Y (push z) a)
    (hdiag : ∀ a, p (squareSpace Y) (complexCoefficient D hz P hα c p (modelDimension D))
        (pullDual (firstMap Y) a) =
      p (squareSpace Y) (complexCoefficient D hz P hα c p (modelDimension D))
        (pullDual (secondMap Y) a))
    (hnorm : ∀ a, p Y (push (complexCoefficient D hz P hα c p (modelDimension D))) a = a) :
    ∀ k, Odd k → betti Y k = 0 := by
  obtain ⟨n,j,he,hc'⟩ := extend_coefficients D hz P hα ha hb hi
  exact odd_vanishing_of_extension j (p Y) (p _) (p _) push (integrate n) hy he
    (fun z a => hp (mixedMap j) z (pullDual (mixedSecond _ _) a)) (hbase n j) _
    hdiag hproj hnorm (hc' c hc p hp _)

end KingWalterExperiment
