import KroneckerBLMMRTowerDirection
import KroneckerBLMMRTowerFamily
import KroneckerBLMMRTowerCount

/-!
# Product parametrization of a single refinement

Over a set with a continuous representative, send a point and a line
to the refined orbit realizing them. Local representatives suffice for
continuity since equality of refined orbits is equality of lines over
the specified base representative.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags.Tower

variable {m : ℕ} {R : Finset Label} {K : Cut} {t : Bool}

theorem Realizes.eq_iff (hr : R.Nonempty) {i : Rest R K t} (hi : First i)
    {C A B : Rep m R} {l l' : lines (Fintype.card (Rest R K t))}
    (h : Realizes i C l A) (h' : Realizes i C l' B) :
    proj m R (advance K t i.val.val.2) A = proj m R (advance K t i.val.val.2) B ↔
      l = l' := by
  obtain ⟨g,hg,hA,rfl⟩ := h
  obtain ⟨f,hf,hB,rfl⟩ := h'
  rw [lineOf_eq]
  exact refinement_eq (A := A) (B := B) (C := C) hr i hi hg hf hA hB

theorem refinement_chart (hr : R.Nonempty) (i : Rest R K t) (hi : First i)
    (D : Set (Partial m R K)) (a : D → Rep m R) (ha : Continuous a)
    (hs : ∀ x, proj m R K (a x) = x.val) :
    let F := lines (Fintype.card (Rest R K t))
    let H := advance K t i.val.val.2
    let f := forget m R (le_advance i)
    ∃ g : D × F → Partial m R H, Continuous g ∧ Function.Injective g ∧
      (∀ z, f (g z) = z.1.val) ∧ (∀ y, f y ∈ D → ∃ z, g z = y) ∧
      ∀ z, ∃ O : Set (D × F), IsOpen O ∧ z ∈ O ∧
        ∃ r : O → Rep m R, Continuous r ∧ ∀ u, proj m R H (r u) = g u.val := by
  intro F H f
  have hex (z : D × F) : ∃ A : Rep m R, Realizes i (a z.1) z.2 A := by
    obtain ⟨O,_,hz,r,_,h⟩ := realizes_local i a ha z
    exact ⟨_,h ⟨z,hz⟩⟩
  choose A hA using hex
  let g : D × F → Partial m R H := fun z => proj m R H (A z)
  have hlocal (z : D × F) : ∃ O : Set (D × F), IsOpen O ∧ z ∈ O ∧
      ∃ r : O → Rep m R, Continuous r ∧ ∀ u, proj m R H (r u) = g u.val := by
    obtain ⟨O,ho,hz,r,hc,h⟩ := realizes_local i a ha z
    exact ⟨O,ho,hz,r,hc,fun u => ((h u).eq_iff hr hi (hA u.val)).mpr rfl⟩
  have hp (z : D × F) : f (g z) = z.1.val := by
    obtain ⟨q,hq,h,_⟩ := hA z
    exact ((proj_eq (K := K) (A z) (a z.1)).mpr ⟨q,hq,h⟩).trans (hs _)
  refine ⟨g,?_,?_,hp,?_,hlocal⟩
  · rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨O,ho,hz,r,hc,he⟩ := hlocal z
    have h : ContinuousOn g O := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : O.domRestrict g = proj m R H ∘ r := funext fun u => (he u).symm
      rw [e]
      exact (continuous_proj m R H).comp hc
    exact h.continuousAt (ho.mem_nhds hz)
  · rintro ⟨x,l⟩ ⟨y,k⟩ he
    have hxy : x = y := Subtype.ext
      ((hp (x,l)).symm.trans ((congrArg f he).trans (hp (y,k))))
    subst y
    have hl : l = k := ((hA (x,l)).eq_iff hr hi (hA (x,k))).mp he
    exact Prod.ext rfl hl
  · intro y hy
    let x : D := ⟨f y,hy⟩
    obtain ⟨B,hB⟩ := proj_surjective m R H y
    have hb : proj m R K B = proj m R K (a x) := (congrArg f hB).trans (hs x).symm
    obtain ⟨q,hq,h⟩ := (proj_eq (K := K) B (a x)).mp hb
    let l : F := lineOf (α := Rest R K t) ⟨direction i q,direction_ne i hq⟩
    have hl : Realizes i (a x) l B := ⟨q,hq,h,rfl⟩
    exact ⟨(x,l),(((hA (x,l)).eq_iff hr hi hl).mpr rfl).trans hB⟩

end BLMMRPrimitive.Flags.Tower
end
