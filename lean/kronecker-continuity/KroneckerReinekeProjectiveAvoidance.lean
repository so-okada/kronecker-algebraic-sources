import KroneckerReinekeRankAvoidance

/-! Normalization on linear affine charts saves one parameter at the
borderline where the source and target of a block operator are equidimensional.

This step enters the separation of stable Kronecker orbits in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Incidence
open Module Set MeasureTheory
open KroneckerFiniteQuiverHom

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {l a : ℕ} {I : Type} [Fintype I]
  [MeasurableSpace (Fin l → E)] [BorelSpace (Fin l → E)]
  (μ : Measure (Fin l → E)) [μ.IsAddHaarMeasure]

abbrev rank {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] F) :=
  finrank ℂ (LinearMap.range f.toLinearMap)

set_option maxHeartbeats 800000 in
theorem full_null (T : (I → Space a) →L[ℂ] E →L[ℂ] F)
    (hd : Fintype.card I * a = l * finrank ℂ F) :
    μ (bad T {v | v ≠ 0 ∧ rank (T v) = finrank ℂ F}) = 0 := by
  classical
  let V := I → Space a
  let K (i : I) (j : Fin a) := LinearMap.ker
    ((LinearMap.proj j : Space a →ₗ[ℂ] ℂ).comp
      (LinearMap.proj i : V →ₗ[ℂ] Space a))
  let c (i : I) (j : Fin a) : I → Space a := Pi.single i (Pi.single j 1)
  let chart (i : I) (j : Fin a) := fun u : K i j => T (u.val + c i j)
  let S (i : I) (j : Fin a) := {u : K i j | rank (chart i j u) = finrank ℂ F}
  have hz (i : I) (j : Fin a) : μ (bad (chart i j) (S i j)) = 0 := by
    refine bad_null μ _ (T.differentiable.comp
      ((K i j).subtypeL.differentiable.add (differentiable_const (c i j)))) _ ?_
    intro u hu
    change finrank ℂ (K i j) < l * rank (chart i j u)
    rw [show rank (chart i j u) = finrank ℂ F from hu, ← hd]
    have hk : K i j ≠ ⊤ := by
      intro h
      have hmem : c i j ∈ K i j := by rw [h]; exact Submodule.mem_top
      change c i j i j = 0 at hmem
      simp [c] at hmem
    have hV : finrank ℂ V = Fintype.card I * a := by simp [V, Space, finrank_pi_fintype]
    exact ((K i j).finrank_lt hk).trans_eq hV
  have hz' : μ (⋃ i, ⋃ j, bad (chart i j) (S i j)) = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null (hz i)
  refine measure_mono_null ?_ hz'
  rintro w ⟨v,⟨hv,hr⟩,hw⟩
  obtain ⟨i,j,hij⟩ : ∃ i j, v i j ≠ 0 := by
    by_contra! h
    exact hv (funext fun i => funext (h i))
  let z := (v i j)⁻¹
  have hz0 : z ≠ 0 := inv_ne_zero hij
  let u : K i j := ⟨z • v - c i j, by
    change z * v i j - (Pi.single i (Pi.single j (1 : ℂ)) : I → Space a) i j = 0
    simp [z, hij]⟩
  have he : chart i j u = z • T v := by
    change T (z • v - c i j + c i j) = _
    rw [sub_add_cancel, map_smul]
  refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,u,?_,?_⟩⟩
  · change rank (chart i j u) = finrank ℂ F
    have heq : LinearMap.range (chart i j u).toLinearMap = LinearMap.range (T v).toLinearMap := by
      rw [he]
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨z • x, map_smul (T v) z x⟩
      · rintro ⟨x,rfl⟩
        refine ⟨z⁻¹ • x,?_⟩
        change z • T v (z⁻¹ • x) = T v x
        rw [map_smul, smul_inv_smul₀ hz0]
    unfold rank
    rw [heq]
    exact hr
  · intro k
    rw [he]
    change z • T v (w k) = 0
    rw [hw, smul_zero]

end Reineke.Incidence
