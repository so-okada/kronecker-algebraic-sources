import KroneckerBLMMRFlagShear
import KroneckerBLMMRFlagOrbits
import KroneckerBLMMRFlagStability

/-!
# Isomorphisms on a stable locus

For stable points of a common nonempty label set, a nonzero filtered
intertwiner is an isomorphism. The kernel and image weight bounds give
bijectivity on both arms. Injectivity then forces each filtered step to
map onto itself, since source and target use the same flag.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R : Finset Label} {θ : Parameter} {A B : Blocks m R R}

private theorem iso_kernel_witness (hr : R.Nonempty) (h : FilteredIso A B) :
    ∃ f : Changes R R, f ≠ 0 ∧ coboundary A B f = 0 := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf⟩ := exists_change (fun t => (g t).toLinearMap)
    (fun t i x hx => (hg t i x).mpr hx)
  refine ⟨f, ?_, ?_⟩
  · intro hzero
    obtain ⟨i, hi⟩ := hr
    let x : Fibre R i.1 := fun _ => 1
    have hz : filterMap f i.1 x = 0 := by
      funext j
      simp [filterMap_apply, (changeEntry_eq_zero_iff f).mpr hzero]
    rw [hf] at hz
    have hx : x = 0 := (g i.1).injective (hz.trans (map_zero (g i.1)).symm)
    exact one_ne_zero (congrFun hx ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩)
  · apply offMap_ext
    intro j x
    rw [offMap_coboundary, hf, hf]
    change arrowMap B j (g true x) - g false (arrowMap A j x) = _
    rw [he, sub_self]
    funext k
    simp [offMap_apply]

private theorem stable_bijective (ha : θ.Stable A) (hb : θ.Stable B)
    {f : Changes R R} (hn : f ≠ 0) (hf : Intertwines A B f) (t : Bool) :
    Function.Bijective (filterMap f t) := by
  obtain ⟨hK, hI⟩ := invariant_kernel_image A B f hf
  obtain ⟨hk, hk'⟩ := ha.bound hK
  obtain ⟨hi, hi'⟩ := hb.bound hI
  have hw := weight_kernel_image θ f
  rw [ha.1] at hw
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rcases hk' (by omega) with h | h
    · exact congrFun h t
    · exact (hn (filterMap_zero f (fun u => LinearMap.ker_eq_top.mp (congrFun h u)))).elim
  · apply LinearMap.range_eq_top.mp
    rcases hi' (by omega) with h | h
    · exact (hn (filterMap_zero f (fun u => LinearMap.range_eq_bot.mp (congrFun h u)))).elim
    · exact congrFun h t

/-- On the stable locus the coboundary kernel detects the orbit relation. -/
theorem stable_iso_iff_kernel (hr : R.Nonempty) (ha : θ.Stable A) (hb : θ.Stable B) :
    FilteredIso A B ↔ ∃ f : Changes R R, f ≠ 0 ∧ coboundary A B f = 0 := by
  refine ⟨iso_kernel_witness hr, ?_⟩
  rintro ⟨f, hn, hz⟩
  have hf := (coboundary_eq_zero_iff A B f).mp hz
  let g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t := fun t =>
    LinearEquiv.ofBijective (filterMap f t) (stable_bijective ha hb hn hf t)
  refine ⟨g, ?_, filterMap_commutes A B f hf⟩
  intro t i x
  let P := stepSpace R t i
  have hle : P.map (g t).toLinearMap ≤ P := by
    rintro _ ⟨y, hy, rfl⟩
    exact filterMap_step f t i y hy
  have he := Submodule.eq_of_le_of_finrank_le hle ((g t).finrank_map_eq P).ge
  refine ⟨?_, filterMap_step f t i x⟩
  intro hx
  have hm : g t x ∈ P.map (g t).toLinearMap := by rw [he]; exact hx
  obtain ⟨y, hy, heq⟩ := hm
  have hyx : y = x := (g t).injective heq
  rwa [← hyx]

end BLMMRPrimitive.Flags
end
