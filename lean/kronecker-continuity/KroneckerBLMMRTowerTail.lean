import KroneckerBLMMRTowerOrbit

/-!
# Extending changes of basis on the tail

Restrict coordinates to the labels at or beyond the cut. A change of
basis on these coordinates acts as the identity on the earlier labels
and on the other arm. Extension preserves joint continuity in the
parameter and the vector.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

abbrev Rest (R : Finset Label) (K : Cut) (t : Bool) := ↥(tail R K t)

variable {R : Finset Label} {K : Cut} {t : Bool}

def readTail (K : Cut) (x : Fibre R t) : Rest R K t → ℂ := fun i => x i.val

theorem continuous_readTail (R : Finset Label) (K : Cut) (t : Bool) :
    Continuous (fun x : Fibre R t => readTail K x) :=
  continuous_pi fun i => continuous_apply i.val

variable (u : (Rest R K t → ℂ) ≃ₗ[ℂ] (Rest R K t → ℂ))

private def liftOne (x : Fibre R t) : Fibre R t :=
  fun i => if h : i ∈ tail R K t then u (readTail K x) ⟨i,h⟩ else x i

private theorem read_liftOne (x : Fibre R t) :
    readTail K (liftOne u x) = u (readTail K x) := by
  funext i
  change liftOne u x i.val = _
  rw [liftOne, dite_eq_left i.property]

private theorem undo_liftOne (x : Fibre R t) :
    liftOne u.symm (liftOne u x) = x := by
  funext i
  by_cases h : i ∈ tail R K t
  · rw [liftOne, dite_eq_left h, read_liftOne, LinearEquiv.symm_apply_apply, readTail]
  · simp only [liftOne, dite_eq_right h]

private def liftOneEquiv : Fibre R t ≃ₗ[ℂ] Fibre R t where
  toFun := liftOne u
  invFun := liftOne u.symm
  left_inv := undo_liftOne u
  right_inv := undo_liftOne u.symm
  map_add' := by
    intro x y
    have he : readTail K (x + y) = readTail K x + readTail K y := rfl
    funext i
    by_cases h : i ∈ tail R K t
    · simp only [liftOne, dite_eq_left h, he, map_add, Pi.add_apply]
    · simp only [liftOne, dite_eq_right h, Pi.add_apply]
  map_smul' := by
    intro c x
    change liftOne u (c • x) = c • liftOne u x
    have he : readTail K (c • x) = c • readTail K x := rfl
    funext i
    by_cases h : i ∈ tail R K t
    · simp only [liftOne, dite_eq_left h, he, map_smul, Pi.smul_apply]
    · simp only [liftOne, dite_eq_right h, Pi.smul_apply]

def extendTail : Gauge R :=
  Function.update (fun s => LinearEquiv.refl ℂ (Fibre R s)) t (liftOneEquiv u)

private theorem extendTail_self : extendTail u t = liftOneEquiv u := by
  simp [extendTail]

private theorem extendTail_other {s : Bool} (h : s ≠ t) :
    extendTail u s = LinearEquiv.refl ℂ (Fibre R s) := by
  rw [extendTail, Function.update_of_ne h]

theorem read_extendTail (x : Fibre R t) :
    readTail K (extendTail u t x) = u (readTail K x) := by
  rw [extendTail_self]
  exact read_liftOne u x

theorem inv_extendTail : inv (extendTail u) = extendTail u.symm := by
  funext s
  change (extendTail u s).symm = extendTail u.symm s
  by_cases h : s = t
  · subst s
    rw [extendTail_self, extendTail_self]
    rfl
  · rw [extendTail_other u h, extendTail_other u.symm h]
    rfl

private theorem extendTail_fixed (s : Bool) (k : ℕ) (hk : k < K s)
    (x : Fibre R s) (hx : x ∈ stepSpace R s k) : extendTail u s x = x := by
  by_cases h : s = t
  · subst s
    have hz : readTail K x = 0 := by
      funext i
      exact (mem_stepSpace t k x).mp hx i.val (hk.trans_le (Finset.mem_filter.mp i.property).2)
    rw [extendTail_self]
    change liftOne u x = x
    funext i
    by_cases hi : i ∈ tail R K t
    · rw [liftOne, dite_eq_left hi, hz, map_zero]
      exact (congrFun hz ⟨i,hi⟩).symm
    · rw [liftOne, dite_eq_right hi]
  · rw [extendTail_other u h]
    rfl

theorem keeps_extendTail : Keeps K (extendTail u) := by
  intro s k hk x
  constructor
  · intro hx
    have he := extendTail_fixed u.symm s k hk _ hx
    rw [← inv_extendTail, inv, LinearEquiv.symm_apply_apply] at he
    rw [he]
    exact hx
  · intro hx
    rwa [extendTail_fixed u s k hk x hx]

theorem continuous_extendTail {X : Type} [TopologicalSpace X]
    (f : X → ((Rest R K t → ℂ) ≃ₗ[ℂ] (Rest R K t → ℂ)))
    (hf : Continuous (fun p : X × (Rest R K t → ℂ) => f p.1 p.2)) (s : Bool) :
    Continuous (fun p : X × Fibre R s => extendTail (f p.1) s p.2) := by
  by_cases h : s = t
  · subst s
    have hc : Continuous (fun p : X × Fibre R t => f p.1 (readTail K p.2)) :=
      hf.comp (continuous_fst.prodMk ((continuous_readTail R K t).comp continuous_snd))
    simp only [extendTail_self]
    apply continuous_pi
    intro i
    change Continuous (fun p : X × Fibre R t => liftOne (f p.1) p.2 i)
    by_cases hi : i ∈ tail R K t
    · simp only [liftOne, dite_eq_left hi]
      exact (continuous_apply (⟨i,hi⟩ : Rest R K t)).comp hc
    · simp only [liftOne, dite_eq_right hi]
      exact (continuous_apply i).comp continuous_snd
  · have he (x : X) : extendTail (f x) s = LinearEquiv.refl ℂ (Fibre R s) :=
      extendTail_other (f x) h
    simp only [he]
    exact continuous_snd

end BLMMRPrimitive.Flags.Tower
end
