import KingWalterBundles

/-! Continuous linear arrow maps between the vertex bundles. The representation
in each fiber is stable and projects to the corresponding point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerFiniteQuiverHom KroneckerStableOrbitEuler
open scoped Matrix Topology

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)

def fiberRepresentative (x : Y) : Representatives D :=
  localRep D hz P x ⟨x, (sectionDomain_spec D hz P x).2.1⟩

theorem fiberRepresentative_projects (x : Y) : P.project (fiberRepresentative D hz P x) = x :=
  (localRep_spec D hz P x).2 _

def bundleArrow (a : D.A) (x : Y) :
    (vertexBundle D hz P hα (D.source a)).Fiber x →ₗ[ℂ]
      (vertexBundle D hz P hα (D.target a)).Fiber x :=
  Matrix.toLin' ((fiberRepresentative D hz P x).val a)

def totalArrow (a : D.A) :
    (vertexBundle D hz P hα (D.source a)).TotalSpace →
      (vertexBundle D hz P hα (D.target a)).TotalSpace :=
  fun u => ⟨u.1, bundleArrow D hz P hα a u.1 u.2⟩

theorem arrow_chart (a : D.A) (i : Y)
    (u : (vertexBundle D hz P hα (D.source a)).TotalSpace)
    (hi : u.1 ∈ sectionDomain D hz P i) :
    (vertexBundle D hz P hα (D.target a)).localTriv i (totalArrow D hz P hα a u) =
      (u.1, (localRep D hz P i ⟨u.1, hi⟩).val a *ᵥ
        ((vertexBundle D hz P hα (D.source a)).localTriv i u).2) := by
  have h := transition_intertwines D hz P hα u.1 i u.1 (sectionDomain_spec D hz P u.1).2.1 hi a
  apply Prod.ext
  · rfl
  · let v : Fin (D.dimension (D.source a)) → ℂ := u.2
    have he := congrArg (fun B : Matrix (Fin (D.dimension (D.target a)))
        (Fin (D.dimension (D.source a))) ℂ => Matrix.toLin' B v) h
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply] at he
    exact he

theorem totalArrow_continuous (a : D.A) : Continuous (totalArrow D hz P hα a) := by
  let S := vertexBundle D hz P hα (D.source a)
  let T := vertexBundle D hz P hα (D.target a)
  let f := totalArrow D hz P hα a
  have h (i : Y) : ContinuousOn (T.localTriv i ∘ f) (S.localTriv i).source := by
    rw [continuousOn_iff_continuous_domRestrict]
    let W := (S.localTriv i).source
    let p : W → sectionDomain D hz P i := fun u => ⟨u.val.1, u.property⟩
    have hp : Continuous p := (S.continuous_proj.comp continuous_subtypeVal).subtype_mk _
    have hc := (localRep_spec D hz P i).1.comp hp
    have hm : Continuous (fun u : W => (localRep D hz P i (p u)).val a) :=
      (continuous_apply a).comp (continuous_subtypeVal.comp hc)
    have hs := continuousOn_iff_continuous_domRestrict.mp (S.localTriv i).continuousOn
    have ht := (continuous_subtypeVal.comp hp).prodMk (hm.matrix_mulVec hs.snd)
    exact ht.congr fun u => (arrow_chart D hz P hα a i u.val u.property).symm
  apply continuous_iff_continuousAt.mpr
  intro u
  let i := u.1
  have hs : u ∈ (S.localTriv i).source := (S.mem_localTriv_source i u).mpr (S.mem_baseSet_at i)
  have ht : f ⁻¹' (T.localTriv i).source ∈ 𝓝 u :=
    (S.localTriv i).open_source.mem_nhds hs
  apply ((T.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
  exact (h i).continuousAt ((S.localTriv i).open_source.mem_nhds hs)

/-- A family over any presentation, with the prescribed isomorphism class at each point. -/
theorem tautological_family (hb : Balanced D) (hi : Indivisible D) :
    ∃ (β : D.V → ℤ) (hβ : degree D β = 1),
      (∀ a, Continuous (totalArrow D hz P hβ a)) ∧
      ∀ x, P.project (fiberRepresentative D hz P x) = x := by
  obtain ⟨β,hβ⟩ := degree_one D hz hb hi
  exact ⟨β, hβ, totalArrow_continuous D hz P hβ, fiberRepresentative_projects D hz P⟩

end KingWalterExperiment
