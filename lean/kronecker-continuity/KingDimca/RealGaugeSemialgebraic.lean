import RealGaugeCoordinates
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

/-!
The closed matrix-pair gauge model is semialgebraic. Its multiplication and
inverse have polynomial coordinate formulas. These formulas are proved to
be the operations transported from the production product-GL group.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerRingQuiverFamilies RealPolynomialComplex
open scoped KingDimcaExperiment

/-- Real and imaginary coordinates of finitely many complex polynomial
expressions form a semialgebraic map. -/
theorem isSemialgebraicMap_encodeComplex_eval {σ τ : Type} [Finite τ]
    (P : τ → RealPolynomialComplex σ) :
    TauCeti.IsSemialgebraicMap (fun x => encodeComplex (fun i => (P i).eval x)) := by
  have heq : (fun x => encodeComplex (fun i => (P i).eval x)) =
      fun x (i : τ × Bool) => MvPolynomial.eval x
        (if i.2 then (P i.1).im else (P i.1).re) := by
    funext x i
    rcases i with ⟨i, b⟩
    cases b <;> rfl
  rw [heq]
  exact TauCeti.isSemialgebraicMap_eval _

variable {V : Type} (d : V → ℕ)

def vertexCoordinatePolynomial {σ : Type} (f : RealVertexEntry d → σ)
    (v : V) (i j : Fin (d v)) : RealPolynomialComplex σ :=
  coord (f (⟨v, i, j⟩, false)) (f (⟨v, i, j⟩, true))

def vertexProductPolynomial {σ : Type} (f g : RealVertexEntry d → σ)
    (v : V) (i j : Fin (d v)) : RealPolynomialComplex σ :=
  sum fun k : Fin (d v) =>
    mul (vertexCoordinatePolynomial d f v i k) (vertexCoordinatePolynomial d g v k j)

@[simp] theorem eval_vertexCoordinatePolynomial {σ : Type}
    (f : RealVertexEntry d → σ) (v : V) (i j : Fin (d v)) (x : σ → ℝ) :
    (vertexCoordinatePolynomial d f v i j).eval x = decodeVertexMap d (x ∘ f) v i j := by
  simp [vertexCoordinatePolynomial, decodeVertexMap, decodeComplex]

@[simp] theorem eval_vertexProductPolynomial {σ : Type}
    (f g : RealVertexEntry d → σ) (v : V) (i j : Fin (d v)) (x : σ → ℝ) :
    (vertexProductPolynomial d f g v i j).eval x =
      (decodeVertexMap d (x ∘ f) v * decodeVertexMap d (x ∘ g) v) i j := by
  simp [vertexProductPolynomial, Matrix.mul_apply]

variable [Fintype V]

theorem vertexProduct_identity_isSemialgebraic {σ : Type}
    (f g : RealVertexEntry d → σ) :
    TauCeti.IsSemialgebraic {x : σ → ℝ |
      ∀ v, decodeVertexMap d (x ∘ f) v * decodeVertexMap d (x ∘ g) v = 1} := by
  classical
  have h := TauCeti.IsSemialgebraic.iInter fun v =>
    TauCeti.IsSemialgebraic.iInter fun i : Fin (d v) =>
      TauCeti.IsSemialgebraic.iInter fun j : Fin (d v) =>
        realRingDefinable_isSemialgebraic
          ((sub (vertexProductPolynomial d f g v i j)
            (const ((1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) i j))).zero_definable)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_iInter, eval_sub, eval_vertexProductPolynomial, eval_const,
    sub_eq_zero]
  constructor
  · intro hx v i j
    exact congrFun (congrFun (hx v) i) j
  · intro hx v
    exact Matrix.ext (hx v)

theorem realGaugeLocus_isSemialgebraic : TauCeti.IsSemialgebraic (realGaugeLocus d) :=
  (vertexProduct_identity_isSemialgebraic d Sum.inl Sum.inr).inter
    (vertexProduct_identity_isSemialgebraic d Sum.inr Sum.inl)

def rawGaugeMultiply (x : RealGaugeEntry d ⊕ RealGaugeEntry d → ℝ) :
    RealGaugeEntry d → ℝ :=
  Sum.elim
    (encodeVertexMap d fun v => gaugeForward d (x ∘ Sum.inl) v *
      gaugeForward d (x ∘ Sum.inr) v)
    (encodeVertexMap d fun v => gaugeBackward d (x ∘ Sum.inr) v *
      gaugeBackward d (x ∘ Sum.inl) v)

theorem rawGaugeMultiply_isSemialgebraicMap : TauCeti.IsSemialgebraicMap (rawGaugeMultiply d) := by
  have hf := isSemialgebraicMap_encodeComplex_eval
    (σ := RealGaugeEntry d ⊕ RealGaugeEntry d)
    (fun i : MatrixEntry d d => vertexProductPolynomial d
      (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) i.1 i.2.1 i.2.2)
  have hb := isSemialgebraicMap_encodeComplex_eval
    (σ := RealGaugeEntry d ⊕ RealGaugeEntry d)
    (fun i : MatrixEntry d d => vertexProductPolynomial d
      (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr) i.1 i.2.1 i.2.2)
  unfold rawGaugeMultiply
  simpa only [eval_vertexProductPolynomial, Function.comp_assoc,
    encodeVertexMap, gaugeForward, gaugeBackward] using hf.sumElim hb

omit [Fintype V] in
theorem rawGaugeMultiply_eq_mul (g h : realGaugeLocus d) :
    rawGaugeMultiply d (Sum.elim g.val h.val) = (g * h).val := by
  rfl

def rawGaugeInverse (z : RealGaugeEntry d → ℝ) : RealGaugeEntry d → ℝ := z ∘ Sum.swap

theorem rawGaugeInverse_isSemialgebraicMap : TauCeti.IsSemialgebraicMap (rawGaugeInverse d) := by
  have heq : rawGaugeInverse d = fun z (i : RealGaugeEntry d) =>
      MvPolynomial.eval z (MvPolynomial.X i.swap) := by
    funext z i
    simp [rawGaugeInverse]
  rw [heq]
  exact TauCeti.isSemialgebraicMap_eval _

omit [Fintype V] in
theorem rawGaugeInverse_eq_inv (g : realGaugeLocus d) : rawGaugeInverse d g.val = (g⁻¹).val := by
  funext i
  rcases i with i | i <;> rcases i with ⟨⟨v, i, j⟩, b⟩ <;> cases b <;> rfl

end KingDimcaExperiment

#print axioms KingDimcaExperiment.realGaugeLocus_isSemialgebraic
#print axioms KingDimcaExperiment.rawGaugeMultiply_isSemialgebraicMap
#print axioms KingDimcaExperiment.rawGaugeMultiply_eq_mul
#print axioms KingDimcaExperiment.rawGaugeInverse_isSemialgebraicMap
#print axioms KingDimcaExperiment.rawGaugeInverse_eq_inv
