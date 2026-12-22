import KroneckerBLMMRFlagClosedKernel
import KroneckerBLMMRFlagCokernel

/-!
# Openness of the locus of extension coordinates

When the dimensions agree a linear map fails to be bijective precisely
when its kernel meets the unit sphere. Projecting this incidence along
the compact sphere gives a closed set of parameters.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem isOpen_bijective_family {X V W : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (F : X → V →ₗ[ℂ] W) (hc : Continuous (fun p : X × V => F p.1 p.2)) :
    IsOpen {x | Function.Bijective (F x)} := by
  by_cases hd : Module.finrank ℂ V = Module.finrank ℂ W
  case neg =>
    have he : {x | Function.Bijective (F x)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hd (LinearEquiv.ofBijective (F x) hx).finrank_eq
    rw [he]
    exact isOpen_empty
  have he : {x | Function.Bijective (F x)} =
      {x | ∃ v : V, v ≠ 0 ∧ F x v = 0}ᶜ := by
    ext x
    change Function.Bijective (F x) ↔ ¬ ∃ v : V, v ≠ 0 ∧ F x v = 0
    constructor
    · rintro h ⟨v,hn,hv⟩
      exact hn (h.1 (hv.trans (map_zero (F x)).symm))
    · intro hx
      have hi : Function.Injective (F x) := by
        intro a b hab
        by_contra hne
        exact hx ⟨a - b,sub_ne_zero.mpr hne,by rw [map_sub,hab,sub_self]⟩
      refine ⟨hi, LinearMap.range_eq_top.mp ?_⟩
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hi, hd]
  rw [he]
  exact (closed_kernel_family F hc).isOpen_compl

private theorem open_coprod {X V W Z : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z] [ProperSpace V] [ProperSpace Z]
    (F : X → V →ₗ[ℂ] W) (f : Z →ₗ[ℂ] W)
    (hF : Continuous (fun p : X × V => F p.1 p.2)) :
    IsOpen {x | Function.Bijective ((F x).coprod f)} := by
  let a : X × (V × Z) → X × V := fun p => (p.1,p.2.1)
  let b : X × (V × Z) → Z := fun p => p.2.2
  have ha : Continuous a := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hb : Continuous b := continuous_snd.comp continuous_snd
  have h : Continuous (fun p : X × (V × Z) => F p.1 p.2.1 + f p.2.2) :=
    (hF.comp ha).add (f.continuous_of_finiteDimensional.comp hb)
  exact isOpen_bijective_family (fun x => (F x).coprod f) h

set_option maxHeartbeats 1200000 in
theorem isOpen_combined {m n : ℕ} {S T : Finset Label}
    (f : (Fin n → ℂ) →ₗ[ℂ] Blocks m S T) :
    IsOpen {p : Blocks m S S × Blocks m T T | Function.Bijective (combined p.1 p.2 f)} :=
  open_coprod (fun p : Blocks m S S × Blocks m T T => coboundary p.1 p.2) f
    (continuous_coboundary m S T)

end BLMMRPrimitive.Flags
