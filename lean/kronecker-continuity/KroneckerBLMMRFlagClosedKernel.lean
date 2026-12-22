import KroneckerBLMMRFlagCoboundary

/-!
# The locus admitting a nonzero filtered intertwiner

Normalize a nonzero element of the kernel to have norm one. The resulting
incidence set is closed, and projection along the compact unit sphere is
closed. This also handles the case where the space of changes is zero.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem continuous_changeEntry {S T : Finset Label} (i j : Label) :
    Continuous (fun f : Changes S T => changeEntry f i j) := by
  by_cases h : (i,j) ∈ allowed S T
  · simp only [changeEntry, dite_eq_left h]
    exact continuous_apply _
  · simp only [changeEntry, dite_eq_right h]
    exact continuous_const

theorem continuous_coboundary (m : ℕ) (S T : Finset Label) :
    Continuous (fun p : (Blocks m S S × Blocks m T T) × Changes S T =>
      coboundary p.1.1 p.1.2 p.2) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [coboundary_apply]
  apply Continuous.sub
  · apply continuous_finsetSum
    intro k _
    have h : Continuous (fun p : (Blocks m S S × Blocks m T T) × Changes S T =>
        p.1.2 e k j) := by fun_prop
    exact h.mul ((continuous_changeEntry (S := S) (T := T) i.val k.val).comp continuous_snd)
  · apply continuous_finsetSum
    intro k _
    have h : Continuous (fun p : (Blocks m S S × Blocks m T T) × Changes S T =>
        p.1.1 e i k) := by fun_prop
    exact ((continuous_changeEntry (S := S) (T := T) k.val j.val).comp continuous_snd).mul h

theorem closed_kernel_family {X V W : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (F : X → V →ₗ[ℂ] W)
    (hF : Continuous (fun p : X × V => F p.1 p.2)) :
    IsClosed {p : X | ∃ f : V, f ≠ 0 ∧ F p f = 0} := by
  let K := Metric.sphere (0 : V) 1
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)
  let incidence : Set (X × K) :=
    {p | F p.1 p.2.val = 0}
  have hcont : Continuous (fun p : X × K =>
      F p.1 p.2.val) :=
    hF.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hc : IsClosed incidence := isClosed_eq hcont continuous_const
  have he : Prod.fst '' incidence = {p : X |
      ∃ f : V, f ≠ 0 ∧ F p f = 0} := by
    ext p
    constructor
    · rintro ⟨⟨q,f⟩,hf,rfl⟩
      refine ⟨f.val, ?_, hf⟩
      have hn : ‖f.val‖ = 1 := by
        simpa only [K, Metric.mem_sphere, dist_zero_right] using f.property
      intro hz
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    · rintro ⟨f,hne,hf⟩
      have hu : ((‖f‖ : ℂ)⁻¹) • f ∈ K := by
        change ((‖f‖ : ℂ)⁻¹) • f ∈ Metric.sphere (0 : V) 1
        rw [Metric.mem_sphere, dist_zero_right]
        exact norm_smul_inv_norm hne
      refine ⟨(p, ⟨((‖f‖ : ℂ)⁻¹) • f, hu⟩), ?_, rfl⟩
      change F p (((‖f‖ : ℂ)⁻¹) • f) = 0
      rw [map_smul, hf, smul_zero]
  rw [← he]
  exact isClosedMap_fst_of_compactSpace incidence hc

set_option maxHeartbeats 1200000 in
theorem closed_nonzero_kernel (m : ℕ) (R : Finset Label) :
    IsClosed {p : Blocks m R R × Blocks m R R |
      ∃ f : Changes R R, f ≠ 0 ∧ coboundary p.1 p.2 f = 0} := by
  exact closed_kernel_family (fun p : Blocks m R R × Blocks m R R => coboundary p.1 p.2)
    (continuous_coboundary m R R)

end BLMMRPrimitive.Flags
