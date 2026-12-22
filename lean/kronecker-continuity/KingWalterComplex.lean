import KingWalterHomBundles

/-! The continuous morphism on the product and its locus of noninjectivity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies
open scoped Topology

variable (D : Datum)

/-- Naturality of the commutation equations, contravariant in the first argument. -/
theorem complex_natural (M N A B : RepSpace D) (g h : BasisChanges D)
    (hg : ∀ a, (g (D.target a)).val * A a = M a * (g (D.source a)).val)
    (hh : ∀ a, (h (D.target a)).val * N a = B a * (h (D.source a)).val)
    (f : VertexMap D.dimension ℂ) :
    blockChange D D.source D.target g h (pairedComplex D (M,N) f) =
      pairedComplex D (A,B) (blockChange D id id g h f) := by
  funext a
  let u := D.source a
  let v := D.target a
  change (h v).val * (f v * M a - N a * f u) * (g u).val =
    (h v).val * f v * (g v).val * A a - B a * ((h u).val * f u * (g u).val)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (h v).val (N a), hh a,
    Matrix.mul_assoc ((h v).val * f v) (g v).val, hg a]
  simp only [Matrix.mul_assoc]
  rfl

variable (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)

abbrev vertexHomBundle := homBundle D id id hz P hα
abbrev arrowHomBundle := homBundle D D.source D.target hz P hα

def differential (p : Y × Y) :
    (vertexHomBundle D hz P hα).Fiber p →ₗ[ℂ] (arrowHomBundle D hz P hα).Fiber p :=
  matrixComplex D ((fiberRepresentative D hz P p.1).val, (fiberRepresentative D hz P p.2).val)

def totalDifferential : (vertexHomBundle D hz P hα).TotalSpace →
    (arrowHomBundle D hz P hα).TotalSpace :=
  fun u => ⟨u.1, differential D hz P hα u.1 u.2⟩

theorem differential_chart (i : Y × Y) (u : (vertexHomBundle D hz P hα).TotalSpace)
    (hi : u.1 ∈ pairDomain D hz P i) :
    (arrowHomBundle D hz P hα).localTriv i (totalDifferential D hz P hα u) =
      (u.1, pairedComplex D ((localRep D hz P i.1 ⟨u.1.1, hi.1⟩).val,
          (localRep D hz P i.2 ⟨u.1.2, hi.2⟩).val)
        ((vertexHomBundle D hz P hα).localTriv i u).2) := by
  apply Prod.ext
  · rfl
  · exact complex_natural D (fiberRepresentative D hz P u.1.1).val
      (fiberRepresentative D hz P u.1.2).val (localRep D hz P i.1 ⟨u.1.1,hi.1⟩).val
      (localRep D hz P i.2 ⟨u.1.2,hi.2⟩).val (transition D hz P hα i.1 u.1.1 u.1.1)
      (transition D hz P hα u.1.2 i.2 u.1.2)
      (transition_intertwines D hz P hα i.1 u.1.1 u.1.1 hi.1
        (sectionDomain_spec D hz P u.1.1).2.1)
      (transition_intertwines D hz P hα u.1.2 i.2 u.1.2 (sectionDomain_spec D hz P u.1.2).2.1 hi.2)
      u.2

theorem totalDifferential_continuous : Continuous (totalDifferential D hz P hα) := by
  let S := vertexHomBundle D hz P hα
  let T := arrowHomBundle D hz P hα
  let f := totalDifferential D hz P hα
  have h (i : Y × Y) : ContinuousOn (T.localTriv i ∘ f) (S.localTriv i).source := by
    rw [continuousOn_iff_continuous_domRestrict]
    let W := (S.localTriv i).source
    let p : W → sectionDomain D hz P i.1 := fun u => ⟨u.val.1.1, u.property.1⟩
    let q : W → sectionDomain D hz P i.2 := fun u => ⟨u.val.1.2, u.property.2⟩
    have hc : Continuous (fun u : W => u.val.1) := S.continuous_proj.comp continuous_subtypeVal
    have hp : Continuous p := hc.fst.subtype_mk _
    have hq : Continuous q := hc.snd.subtype_mk _
    have ha := (repCoords_continuous D).comp ((localRep_spec D hz P i.1).1.comp hp)
    have hb := (repCoords_continuous D).comp ((localRep_spec D hz P i.2).1.comp hq)
    have hm := (pairedComplex D).continuous.comp (ha.prodMk hb)
    have hs := continuousOn_iff_continuous_domRestrict.mp (S.localTriv i).continuousOn
    have ht := hc.prodMk (hm.clm_apply hs.snd)
    exact ht.congr fun u => (differential_chart D hz P hα i u.val u.property).symm
  apply continuous_iff_continuousAt.mpr
  intro u
  let i := u.1
  have hs : u ∈ (S.localTriv i).source := (S.mem_localTriv_source i u).mpr (S.mem_baseSet_at i)
  have ht : f ⁻¹' (T.localTriv i).source ∈ 𝓝 u := (S.localTriv i).open_source.mem_nhds hs
  apply ((T.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
  exact (h i).continuousAt ((S.localTriv i).open_source.mem_nhds hs)

attribute [local instance] Classical.propDecidable

theorem matrix_kernel_rank (x y : Y) :
    Module.finrank ℂ (LinearMap.ker (matrixComplex D
      ((fiberRepresentative D hz P x).val, (fiberRepresentative D hz P y).val))) =
        if x = y then 1 else 0 := by
  split
  · rename_i he
    subst y
    let M := fiberRepresentative D hz P x
    let K := LinearMap.ker (matrixComplex D (M.val, M.val))
    have hid : vertexIdentity D ∈ K := (complex_identity D M.val M.val).trans (sub_self _)
    let w : K := ⟨vertexIdentity D, hid⟩
    have hw : w ≠ 0 := fun h => unit_vertex_ne D hz (congrArg Subtype.val h)
    apply (finrank_eq_one_iff_of_ne_zero' w hw).mpr
    intro v
    obtain ⟨c, hc⟩ := kernel_scalar D hz M v.val v.property
    exact ⟨c, Subtype.ext hc.symm⟩
  · rename_i hxy
    let M := fiberRepresentative D hz P x
    let N := fiberRepresentative D hz P y
    have hk : LinearMap.ker (matrixComplex D (M.val, N.val)) = ⊥ := by
      apply eq_bot_iff.mpr
      intro f hf
      by_contra hn
      have hmn := (P.fibers M N).mpr (orbit_of_intertwiner D M N f hn hf)
      exact hxy ((fiberRepresentative_projects D hz P x).symm.trans
        (hmn.trans (fiberRepresentative_projects D hz P y)))
    rw [hk]
    simp

theorem differential_kernel (x y : Y) :
    Module.finrank ℂ (LinearMap.ker (differential D hz P hα (x,y))) =
      if x = y then 1 else 0 :=
  matrix_kernel_rank D hz P x y

theorem blocks_dimension {I : Type} [Fintype I] (s t : I → D.V) :
    Module.finrank ℂ (Blocks D s t) = ∑ k, D.dimension (s k) * D.dimension (t k) := by
  unfold Blocks
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro k _
  rw [Module.finrank_pi_fintype]
  simp [mul_comm]

theorem differential_cokernel (x y : Y) :
    Module.finrank ℂ ((arrowHomBundle D hz P hα).Fiber (x,y) ⧸
      LinearMap.range (differential D hz P hα (x,y))) +
      (∑ v, D.dimension v * D.dimension v) =
      (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) +
        if x = y then 1 else 0 := by
  let : Module.Finite ℂ ((vertexHomBundle D hz P hα).Fiber (x,y)) :=
    inferInstanceAs (Module.Finite ℂ (VertexSpace D))
  let : Module.Finite ℂ ((arrowHomBundle D hz P hα).Fiber (x,y)) :=
    inferInstanceAs (Module.Finite ℂ (ArrowCoords D))
  have hk := (differential D hz P hα (x,y)).finrank_range_add_finrank_ker
  have hq := (LinearMap.range (differential D hz P hα (x,y))).finrank_quotient_add_finrank
  have hv : Module.finrank ℂ ((vertexHomBundle D hz P hα).Fiber (x,y)) =
      ∑ v, D.dimension v * D.dimension v := blocks_dimension D id id
  have ha : Module.finrank ℂ ((arrowHomBundle D hz P hα).Fiber (x,y)) =
      ∑ a, D.dimension (D.source a) * D.dimension (D.target a) :=
    blocks_dimension D D.source D.target
  rw [differential_kernel, hv] at hk
  rw [ha] at hq
  omega

/-- A continuous two-term complex on the product, with a kernel of rank one
precisely on the diagonal, valid also for the finite covers. -/
theorem diagonal_complex (hb : Balanced D) (hi : Indivisible D) :
    ∃ (β : D.V → ℤ) (hβ : degree D β = 1),
      Continuous (totalDifferential D hz P hβ) ∧ ∀ x y : Y,
        Module.finrank ℂ (LinearMap.ker (differential D hz P hβ (x,y))) =
          if x = y then 1 else 0 := by
  obtain ⟨β,hβ⟩ := degree_one D hz hb hi
  exact ⟨β, hβ, totalDifferential_continuous D hz P hβ, differential_kernel D hz P hβ⟩

end KingWalterExperiment
