import KroneckerBLMMRTowerModel

/-!
# Unit intertwiners preserving the prescribed flag steps

For each vector the intertwining equations and the step inclusions
are closed conditions. Their intersection lives over the unit sphere
of the two central endomorphism spaces.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BLMMRPrimitive.Flags.Tower

abbrev EndPair (R : Finset Label) := ∀ t, Fibre R t →L[ℂ] Fibre R t
abbrev UnitPair (R : Finset Label) := ↥(Metric.sphere (0 : EndPair R) 1)

variable {m : ℕ} {R : Finset Label}

def incidence (m : ℕ) (R : Finset Label) (K : Cut) :
    Set ((Rep m R × Rep m R) × UnitPair R) :=
  {p | (∀ t k, k < K t → ∀ x, x ∈ stepSpace R t k → p.2.val t x ∈ stepSpace R t k) ∧
    ∀ j x, p.2.val false (arrowMap p.1.1.val j x) = arrowMap p.1.2.val j (p.2.val true x)}

private theorem continuous_arrow {X : Type} [TopologicalSpace X] {A : X → Blocks m R R}
    {x : X → Fibre R true} (j : Fin m) (hA : Continuous A) (hx : Continuous x) :
    Continuous (fun p => arrowMap (A p) j (x p)) := by
  apply continuous_pi
  intro k
  simp only [arrowMap_apply]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply k).comp ((continuous_apply i).comp ((continuous_apply j).comp hA))).mul
    ((continuous_apply i).comp hx)

theorem incidence_closed (m : ℕ) (R : Finset Label) (K : Cut) :
    IsClosed (incidence m R K) := by
  let X := (Rep m R × Rep m R) × UnitPair R
  have he : incidence m R K =
      (⋂ t, ⋂ k, ⋂ _ : k < K t, ⋂ x : Fibre R t, ⋂ _ : x ∈ stepSpace R t k,
        {p : X | p.2.val t x ∈ stepSpace R t k}) ∩
      (⋂ j, ⋂ x : Fibre R true, {p : X | p.2.val false (arrowMap p.1.1.val j x) =
        arrowMap p.1.2.val j (p.2.val true x)}) := by
    ext p
    simp only [incidence, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  have hf (t : Bool) : Continuous (fun p : X => p.2.val t) :=
    (continuous_apply t).comp (continuous_subtypeVal.comp continuous_snd)
  have ha : Continuous (fun p : X => p.1.1.val) := continuous_subtypeVal.comp continuous_fst.fst
  have hb : Continuous (fun p : X => p.1.2.val) := continuous_subtypeVal.comp continuous_fst.snd
  rw [he]
  apply IsClosed.inter
  · refine isClosed_iInter fun t => isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    have hc : Continuous (fun p : X => p.2.val t x) := (hf t).clm_apply continuous_const
    exact (stepSpace R t k).isClosed_of_finiteDimensional.preimage hc
  · refine isClosed_iInter fun j => isClosed_iInter fun x => ?_
    have h1 : Continuous (fun p : X => p.2.val false (arrowMap p.1.1.val j x)) :=
      (hf false).clm_apply (continuous_arrow j ha continuous_const)
    have h2 : Continuous (fun p : X => arrowMap p.1.2.val j (p.2.val true x)) :=
      continuous_arrow j hb ((hf true).clm_apply continuous_const)
    exact isClosed_eq h1 h2

end BLMMRPrimitive.Flags.Tower
end
