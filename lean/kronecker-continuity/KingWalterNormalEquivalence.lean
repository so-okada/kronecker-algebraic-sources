import KingWalterRadialHomotopy

/-! The normal projection itself is a homotopy equivalence on the punctured sets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace KingWalterExperiment
open scoped ContinuousMap

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev nonzeroVectors (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  normalComplement Set.univ (ContinuousLinearMap.id ℝ E)

theorem normal_equiv (B : Set V) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : V) ∈ B)
    (L : V →L[ℝ] E) (R : E →L[ℝ] V) (hr : ∀ x, L (R x) = x) :
    ∃ e : normalComplement B L ≃ₕ nonzeroVectors E,
      ∀ x : normalComplement B L, (e x).val = L x.val := by
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp ho 0 hz
  let f : C(normalComplement B L,nonzeroVectors E) :=
    ⟨fun x => ⟨L x.val,Set.mem_univ _,x.property.2⟩,
      (L.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let g : C(nonzeroVectors E,normalComplement B L) :=
    ⟨fun y => ⟨shrinkFactor d (R y.val) • R y.val,hsub (shrinkFactor_mem hd _),by
      change L (shrinkFactor d (R y.val) • R y.val) ≠ 0
      rw [map_smul,hr]
      exact smul_ne_zero (shrinkFactor_pos hd _).ne' (show y.val ≠ 0 from y.property.2)⟩,
      by
        have h : Continuous (fun y : nonzeroVectors E => R y.val) :=
          R.continuous.comp continuous_subtypeVal
        exact (((shrinkFactor_continuous d).comp h).smul h).subtype_mk _⟩
  have he (y : nonzeroVectors E) : L (g y).val = shrinkFactor d (R y.val) • y.val := by
    change L (shrinkFactor d (R y.val) • R y.val) = _
    rw [map_smul,hr]
  have h1 : (g.comp f).Homotopic (ContinuousMap.id _) :=
    ray_homotopy B hb L _ (fun x => ⟨_,shrinkFactor_pos hd _,he (f x)⟩)
  have h2 : (f.comp g).Homotopic (ContinuousMap.id _) :=
    ray_homotopy Set.univ convex_univ (ContinuousLinearMap.id ℝ E) _
      (fun y => ⟨_,shrinkFactor_pos hd _,he y⟩)
  exact ⟨⟨f,g,h1,h2⟩,fun _ => rfl⟩

end KingWalterExperiment
