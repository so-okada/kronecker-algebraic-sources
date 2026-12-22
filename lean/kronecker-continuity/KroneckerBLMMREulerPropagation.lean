import KroneckerBLMMRFlagComparison

/-!
# Admissibility throughout the regular chambers

Before the first wall each quotient is empty or a singleton.
At a crossing only the union of the two tied supports can change
its stable locus, so it suffices to establish admissibility there.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler

def ChamberFinite (m : ℕ) (L : Finset Label) (w : Label → ℚ) (x : ℚ) : Prop :=
  ∀ R ∈ family L, Admissible (orbit (locus m w x R))

variable {m : ℕ} {L S T : Finset Label} {w : Label → ℚ} {x c y : ℚ}

private theorem initial_finite (hw : Decreasing L w) (hg : Generic L w)
    (hx : ∀ c ∈ times L w, x < c) : ChamberFinite m L w x := by
  intro R hr
  obtain ⟨hs, hn⟩ := mem_family.mp hr
  rw [initial_locus m hw hg hx hs hn]
  by_cases h : R.card = 1
  · rw [ite_eq_left h]
    let V : Set (Blocks m R R) := Set.univ
    let : Nonempty (orbit V) := ⟨Quotient.mk (orbitRel V) ⟨0, Set.mem_univ _⟩⟩
    let : Subsingleton (orbit V) := orbit_singleton m h
    exact singleton_admissible (orbit V)
  · rw [ite_eq_right h]
    let := orbit_empty m R
    exact empty_admissible _

private theorem finite_across (hg : Generic L w) (hx : x ∉ times L w) (hy : y ∉ times L w)
    (hxc : x < c) (hcy : c < y) (h₁ : Clear L w x c) (h₂ : Clear L w c y)
    (ht : Tied L w c S T) (hr : rate T < rate S) (hu : ChamberFinite m L w x)
    (ha : Admissible (orbit (side m w c (S ∪ T) S))) : ChamberFinite m L w y := by
  intro R hR
  by_cases he : R = S ∪ T
  · subst R
    rw [(adjacent_loci m hg hx hy hxc hcy h₁ h₂ ht hr).2]
    exact ha
  · have heq := same_tests_across hg hx hy hxc hcy h₁ h₂ ht (mem_family.mp hR).1 he
    rw [← locus_eq m heq]
    exact hu R hR

theorem chamber_finite (hw : Decreasing L w) (hg : Generic L w)
    (step : ∀ x c y S T, x < c → c < y → x ∉ times L w → y ∉ times L w →
      Clear L w x c → Clear L w c y → Tied L w c S T → rate T < rate S →
      ChamberFinite m L w x → Admissible (orbit (side m w c (S ∪ T) S)))
    {y : ℚ} (hy : y ∉ times L w) : ChamberFinite m L w y := by
  obtain ⟨x, _, hxy, _, _, hstart, _⟩ := extremes (times L w) y y
  have hx : x ∉ times L w := fun h => lt_irrefl x (hstart x h)
  refine interval_chain (times L w) (fun u v => ChamberFinite m L w u → ChamberFinite m L w v)
    (fun _ _ _ huv hvz hu => hvz (huv hu)) ?_ x y hxy hx hy (initial_finite hw hg hstart)
  intro u v huv hu hv one hfin
  by_cases h : ∃ c ∈ times L w, u < c ∧ c < v
  · obtain ⟨c, hc, huc, hcv⟩ := h
    have h₁ : Clear L w u c := by
      intro d hd hud hdc
      exact hdc.ne (one d hd hud (hdc.trans hcv) c hc huc hcv)
    have h₂ : Clear L w c v := by
      intro d hd hcd hdv
      exact hcd.ne (one c hc huc hcv d hd (huc.trans hcd) hdv)
    obtain ⟨S, T, ht⟩ := (mem_times hg).mp hc
    rcases lt_or_gt_of_ne (hg.transverse ht) with hr | hr
    · exact finite_across hg hu hv huc hcv h₁ h₂ ht.flip hr hfin
        (step u c v T S huc hcv hu hv h₁ h₂ ht.flip hr hfin)
    · exact finite_across hg hu hv huc hcv h₁ h₂ ht hr hfin
        (step u c v S T huc hcv hu hv h₁ h₂ ht hr hfin)
  · have clear : Clear L w u v := fun c hc huc hcv => h ⟨c, hc, huc, hcv⟩
    intro R hR
    rw [← locus_eq m (same_tests_clear hg hu hv huv clear (mem_family.mp hR).1)]
    exact hfin R hR

end BLMMRPrimitive.Flags
