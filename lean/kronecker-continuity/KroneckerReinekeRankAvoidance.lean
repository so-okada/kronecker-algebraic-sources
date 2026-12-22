import KroneckerSchofieldNull
import KroneckerSchofieldIncidence
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.Module.Projective

/-! A variable linear system with more independent equations than
parameters misses almost every tuple of test vectors. Near a parameter
x, a fixed generalized inverse for T x transports all nearby kernels
into ker (T x), even if the rank jumps.

This step enters the separation of stable Kronecker orbits in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Incidence
open Module Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal NNReal

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem partialInverse (f : E →ₗ[ℂ] F) :
    ∃ g : F →ₗ[ℂ] E, ∀ v, f (g (f v)) = f v := by
  obtain ⟨j,hj⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩))
  obtain ⟨g,hg⟩ := j.exists_extend
  refine ⟨g, fun v => ?_⟩
  have h : g (f v) = j (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hj (f.rangeRestrict v))

theorem null_image [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : X → E} {s : Set X}
    (hf : DifferentiableOn ℂ f s) (h : finrank ℂ X < finrank ℂ E) :
    μ (f '' s) = 0 := by
  let : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ ℂ X
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hd : dimH (f '' s) < finrank ℝ E :=
    hf.dimH_image_le.trans_lt <| (dimH_mono (subset_univ s)).trans_lt <|
      (Real.dimH_univ_eq_finrank X).trans_lt
        (Nat.cast_lt.mpr (KroneckerSchofield.real_rank_lt h))
  have hac : μ ≪ μH[(finrank ℝ E : ℝ)] := absolutelyContinuous_isAddHaarMeasure μ _
  exact measure_zero_of_dimH_lt (d := (finrank ℝ E : ℝ≥0)) hac (mod_cast hd)

variable {l : ℕ} [MeasurableSpace (Fin l → E)] [BorelSpace (Fin l → E)]
  (μ : Measure (Fin l → E)) [μ.IsAddHaarMeasure]

def bad (T : X → E →L[ℂ] F) (s : Set X) : Set (Fin l → E) :=
  {w | ∃ x ∈ s, ∀ i, T x (w i) = 0}

set_option maxHeartbeats 1000000 in
theorem local_null (T : X → E →L[ℂ] F) (hT : Differentiable ℂ T)
    (x : X) (hx : finrank ℂ X < l * finrank ℂ (LinearMap.range (T x).toLinearMap)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ (bad T U) = 0 := by
  let K := LinearMap.ker (T x).toLinearMap
  obtain ⟨g,hg⟩ := partialInverse (T x).toLinearMap
  let G := g.toContinuousLinearMap
  let A := fun y => (1 : E →L[ℂ] E) + G.comp (T y - T x)
  have hA : Differentiable ℂ A := by
    unfold A
    fun_prop
  let U := {y | IsUnit (A y)}
  have hU : IsOpen U := Units.isOpen.preimage hA.continuous
  have hmem : x ∈ U := by
    change IsUnit (A x)
    simp [A]
  refine ⟨U,hU,hmem,?_⟩
  let P := X × (Fin l → K)
  let B : P → Fin l → E := fun p i => Ring.inverse (A p.1) (p.2 i).val
  have hd : finrank ℂ P < finrank ℂ (Fin l → E) := by
    have hr : finrank ℂ (LinearMap.range (T x).toLinearMap) + finrank ℂ K =
        finrank ℂ E := (T x).toLinearMap.finrank_range_add_finrank_ker
    simp only [P, finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [← hr, Nat.mul_add]
    exact Nat.add_lt_add_right hx _
  have hB : DifferentiableOn ℂ B {p : P | p.1 ∈ U} := by
    intro p hp
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro i
    have hi : DifferentiableAt ℂ (fun z : P => Ring.inverse (A z.1)) p :=
      ((hA.comp differentiable_fst) p).inverse hp
    have hj : Differentiable ℂ (fun z : X × (Fin l → K) => K.subtypeL (z.2 i)) :=
      K.subtypeL.differentiable.comp (differentiable_pi.mp differentiable_snd i)
    exact hi.clm_apply (hj p)
  refine measure_mono_null ?_ (null_image μ hB hd)
  rintro w ⟨y,hy,hw⟩
  have hk (i : Fin l) : A y (w i) ∈ K := by
    change T x (w i + g (T y (w i) - T x (w i))) = 0
    have hgi : T x (g (T x (w i))) = T x (w i) := hg _
    rw [hw, zero_sub, map_neg, map_add, map_neg, hgi, add_neg_cancel]
  refine ⟨(y, fun i => ⟨_,hk i⟩), hy, ?_⟩
  funext i
  change (Ring.inverse (A y) * A y) (w i) = w i
  rw [Ring.inverse_mul_cancel (A y) (show IsUnit (A y) from hy)]
  rfl

theorem bad_null (T : X → E →L[ℂ] F) (hT : Differentiable ℂ T) (s : Set X)
    (h : ∀ x ∈ s, finrank ℂ X < l * finrank ℂ (LinearMap.range (T x).toLinearMap)) :
    μ (bad T s) = 0 := by
  choose U ho hu hz using fun x : s => local_null μ T hT x (h x x.property)
  obtain ⟨I,hI,he⟩ := isOpen_iUnion_countable U ho
  refine measure_mono_null (t := ⋃ i ∈ I, bad T (U i)) ?_
    ((measure_biUnion_null_iff hI).mpr (fun i _ => hz i))
  rintro w ⟨x,hx,hw⟩
  have hxU : x ∈ ⋃ i ∈ I, U i := by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxU
  exact mem_iUnion₂.mpr ⟨i,hi,x,hxi,hw⟩

end Reineke.Incidence
