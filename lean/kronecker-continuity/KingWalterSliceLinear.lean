import KingWalterTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A linear splitting of the orbit directions and the quadratic inverse near zero.

For the orbit differential, compare King–Walter (1995), §3, proof of
Theorem 3. Our `tangent D M` sends f to (f_target M_a − M_a f_source)_a,
the negative of their d_M. The local slice uses the inverse function
theorem for the quadratic correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies
open scoped Matrix.Norms.Elementwise Topology

theorem quadratic_local_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E →L[ℂ] E) :
    ∃ (U : Set E) (r : E → E), IsOpen U ∧ 0 ∈ U ∧ ContinuousOn r U ∧ r 0 = 0 ∧
      ∀ x ∈ U, r x + B (r x) (r x) = x := by
  let f : E → E := fun x => x + B x x
  let I := ContinuousLinearMap.id ℂ E
  have hd : HasStrictFDerivAt I I 0 := I.hasStrictFDerivAt
  have hb : HasStrictFDerivAt (fun x => B x x) (0 : E →L[ℂ] E) 0 := by
    have he : B.precompR E (I 0) I + B.precompL E I (I 0) = 0 := by
      ext x
      simp [I]
    rw [← he]
    exact B.hasStrictFDerivAt_of_bilinear hd hd
  have h : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) 0 := by
    have h' := hd.add hb
    rw [add_zero] at h'
    exact h'
  let e := h.toOpenPartialHomeomorph f
  have hs : (0 : E) ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have he : e 0 = 0 := by change f 0 = 0; simp [f]
  refine ⟨e.target, e.symm, e.open_target, he ▸ e.map_source hs, e.continuousOn_invFun,
    ?_, fun x hx => e.right_inv hx⟩
  exact (congrArg e.symm he.symm).trans (e.left_inv hs)

theorem linear_splitting {V E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] (J : V →ₗ[ℂ] E) :
    ∃ F : E →ₗ[ℂ] V, ∀ v, J (F (J v)) = J v := by
  have hsur : Function.Surjective J.rangeRestrict := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  obtain ⟨s, hs⟩ := J.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsur)
  obtain ⟨F, hf⟩ := s.exists_extend
  refine ⟨F, fun v => ?_⟩
  have h : F (J v) = s (J.rangeRestrict v) := LinearMap.congr_fun hf (J.rangeRestrict v)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (J.rangeRestrict v))

abbrev ArrowCoords (D : Datum) :=
  ∀ a : D.A, Fin (D.dimension (D.target a)) → Fin (D.dimension (D.source a)) → ℂ
abbrev VertexSpace (D : Datum) := ∀ v : D.V, Fin (D.dimension v) → Fin (D.dimension v) → ℂ
abbrev Pairs (D : Datum) := ArrowCoords D × ArrowCoords D

def vertexIdentity (D : Datum) : VertexSpace D := (1 : VertexMap D.dimension ℂ)

def matrixComplex (D : Datum) (p : Pairs D) : VertexSpace D →ₗ[ℂ] ArrowCoords D where
  toFun := commutation D.source D.target D.dimension p.1 p.2
  map_add' := by
    intro f g
    have h (X Y : RepSpace D) (u v : VertexMap D.dimension ℂ) :
        commutation D.source D.target D.dimension X Y (u + v) =
          commutation D.source D.target D.dimension X Y u +
          commutation D.source D.target D.dimension X Y v := by
      funext a
      simp only [commutation, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
      abel
    exact h p.1 p.2 f g
  map_smul' := by
    intro c f
    exact KingDimcaExperiment.commutation_smul D.source D.target D.dimension p.1 p.2 f c

theorem commutation_add_pair (D : Datum) (x y z w : RepSpace D)
    (f : VertexMap D.dimension ℂ) :
    commutation D.source D.target D.dimension (x + z) (y + w) f =
      commutation D.source D.target D.dimension x y f +
      commutation D.source D.target D.dimension z w f := by
  funext a
  simp only [commutation, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
  abel

theorem commutation_scale_pair (D : Datum) (x y : RepSpace D)
    (f : VertexMap D.dimension ℂ) (c : ℂ) :
    commutation D.source D.target D.dimension (c • x) (c • y) f =
      c • commutation D.source D.target D.dimension x y f := by
  funext a
  simp only [commutation, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

def pairedComplex (D : Datum) : Pairs D →L[ℂ] VertexSpace D →L[ℂ] ArrowCoords D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p : Pairs D => LinearMap.toContinuousLinearMap (matrixComplex D p)
      map_add' := by
        intro p q
        apply ContinuousLinearMap.ext
        intro f
        exact commutation_add_pair D p.1 p.2 q.1 q.2 f
      map_smul' := by
        intro c p
        apply ContinuousLinearMap.ext
        intro f
        exact commutation_scale_pair D p.1 p.2 f c }

theorem complex_identity (D : Datum) (x y : ArrowCoords D) :
    pairedComplex D (x,y) (vertexIdentity D) = x - y := by
  have h (X Y : RepSpace D) :
      commutation D.source D.target D.dimension X Y 1 = X - Y := by
    funext a
    simp only [commutation, Pi.one_apply, Matrix.one_mul, Matrix.mul_one, Pi.sub_apply]
  exact h x y

def tangent (D : Datum) (M : ArrowCoords D) : VertexSpace D →L[ℂ] ArrowCoords D :=
  pairedComplex D (M,M)

theorem tangent_splitting (D : Datum) (M : ArrowCoords D) :
    ∃ F : ArrowCoords D →L[ℂ] VertexSpace D,
      ∀ v, tangent D M (F (tangent D M v)) = tangent D M v := by
  obtain ⟨F, hF⟩ := linear_splitting (matrixComplex D (M,M))
  exact ⟨LinearMap.toContinuousLinearMap F, hF⟩

def transverse (D : Datum) (M : ArrowCoords D) (F : ArrowCoords D →L[ℂ] VertexSpace D) :
    ArrowCoords D →L[ℂ] ArrowCoords D :=
  ContinuousLinearMap.id ℂ (ArrowCoords D) - (tangent D M).comp F

def correction (D : Datum) (M : ArrowCoords D) (F : ArrowCoords D →L[ℂ] VertexSpace D) :
    Pairs D →L[ℂ] Pairs D →L[ℂ] Pairs D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u : Pairs D =>
        (0 : Pairs D →L[ℂ] ArrowCoords D).prod
          ((pairedComplex D (transverse D M F u.2, u.1)).comp
            (F.comp (ContinuousLinearMap.snd ℂ (ArrowCoords D) (ArrowCoords D))))
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        change ((0 : ArrowCoords D), pairedComplex D (transverse D M F (u.2 + v.2), u.1 + v.1) (F w.2)) =
          ((0 : ArrowCoords D), pairedComplex D (transverse D M F u.2, u.1) (F w.2)) +
          ((0 : ArrowCoords D), pairedComplex D (transverse D M F v.2, v.1) (F w.2))
        rw [map_add, ← Prod.mk_add_mk, map_add, add_apply, Prod.mk_add_mk,
          add_zero]
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro w
        change ((0 : ArrowCoords D), pairedComplex D (transverse D M F (c • u.2), c • u.1) (F w.2)) =
          c • ((0 : ArrowCoords D), pairedComplex D (transverse D M F u.2, u.1) (F w.2))
        rw [map_smul]
        change ((0 : ArrowCoords D), pairedComplex D (c • (transverse D M F u.2, u.1)) (F w.2)) = _
        rw [map_smul, smul_apply, Prod.smul_mk, smul_zero] }

theorem local_slice_equation (D : Datum) (M : ArrowCoords D)
    (F : ArrowCoords D →L[ℂ] VertexSpace D) :
    ∃ (U : Set (ArrowCoords D)) (z : ArrowCoords D → ArrowCoords D),
      IsOpen U ∧ 0 ∈ U ∧ ContinuousOn z U ∧ z 0 = 0 ∧
      ∀ x ∈ U, pairedComplex D (M + transverse D M F (z x), M + x) (vertexIdentity D + F (z x)) = 0 := by
  obtain ⟨W, r, hw, hw0, hc, h0, he⟩ := quadratic_local_inverse (correction D M F)
  let f : ArrowCoords D → Pairs D := fun x => (x,x)
  have hf : Continuous f := continuous_id.prodMk continuous_id
  let z := fun x => (r (f x)).2
  refine ⟨f ⁻¹' W, z, hw.preimage hf, hw0, (hc.comp hf.continuousOn (fun _ h => h)).snd,
    congrArg Prod.snd h0, ?_⟩
  intro x hx
  have h := he (f x) hx
  have h1 : (r (f x)).1 + 0 = x := congrArg Prod.fst h
  rw [add_zero] at h1
  have h2 : z x + pairedComplex D (transverse D M F (z x), (r (f x)).1) (F (z x)) = x :=
    congrArg Prod.snd h
  rw [h1] at h2
  rw [map_add, complex_identity]
  have h3 : (M + transverse D M F (z x), M + x) =
      (M, M) + (transverse D M F (z x), x) := rfl
  rw [h3, map_add, add_apply]
  change M + (z x - tangent D M (F (z x))) - (M + x) +
    (tangent D M (F (z x)) + pairedComplex D (transverse D M F (z x), x) (F (z x))) = 0
  calc
    _ = z x + pairedComplex D (transverse D M F (z x), x) (F (z x)) - x := by abel
    _ = 0 := sub_eq_zero.mpr h2

end KingWalterExperiment
