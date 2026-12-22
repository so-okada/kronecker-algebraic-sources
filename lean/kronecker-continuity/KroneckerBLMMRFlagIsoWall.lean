import KroneckerBLMMRFlagInvariance
import KroneckerBLMMRFlagWallUnique

/-!
# Transport of the subobject at a simple wall

The two sides of the wall are invariant under filtered isomorphisms.
On their difference, the pullback of the distinguished subobject
is independent of which filtered isomorphism realizes the pullback.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}

section
variable {A B : Blocks m R R}

theorem FilteredIso.side_iff (h : FilteredIso A B) (w : Label → ℚ) (c : ℚ)
    (S : Finset Label) : A ∈ side m w c R S ↔ B ∈ side m w c R S := by
  have transfer {C D : Blocks m R R} (f : FilteredIso C D) (hc : C ∈ side m w c R S) :
      D ∈ side m w c R S := by
    constructor
    · intro U hi hn hp
      obtain ⟨V, hv, hn', hp', hj⟩ := f.pull hi hn hp
      rw [← hj]
      exact hc.1 V hv hn' hp'
    · rintro ⟨U, hi, hn, hp, hu⟩
      obtain ⟨V, hv, hn', hp', hj⟩ := f.pull hi hn hp
      exact hc.2 ⟨V, hv, hn', hp', hj.trans hu⟩
  exact ⟨transfer h, transfer h.symm⟩

theorem FilteredIso.changed_iff (h : FilteredIso A B) (w : Label → ℚ) (c : ℚ)
    (S T : Finset Label) :
    A ∈ side m w c R S \ side m w c R T ↔ B ∈ side m w c R S \ side m w c R T :=
  and_congr (h.side_iff w c S) (not_congr (h.side_iff w c T))

theorem WallSubobject.comap {U : Spaces R} (hu : WallSubobject w c B U)
    (g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t)
    (hg : ∀ t i x, g t x ∈ stepSpace R t i ↔ x ∈ stepSpace R t i)
    (he : ∀ e x, g false (arrowMap A e x) = arrowMap B e (g true x)) :
    WallSubobject w c A (fun t => (U t).comap (g t).toLinearMap) := by
  let V : Spaces R := fun t => (U t).comap (g t).toLinearMap
  have hj : jumps V = jumps U := by
    unfold jumps V
    rw [jumpSet_comap (g false) (hg false), jumpSet_comap (g true) (hg true)]
  change WallSubobject w c A V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e x hx
    change g false (arrowMap A e x) ∈ U false
    rw [he]
    exact hu.1 e (g true x) hx
  · intro hv
    rw [hv] at hj
    exact hu.2.1 (eq_of_le_of_jumps bot_le hj).symm
  · intro hv
    rw [hv] at hj
    exact hu.2.2.1 (eq_of_le_of_jumps le_top hj.symm)
  · rw [hj]
    exact hu.2.2.2

end

variable {A B : Blocks m (S ∪ T) (S ∪ T)}
    (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T) (hr : rate S ≠ rate T)

def changedSubobject (ha : A ∈ side m w c (S ∪ T) S \ side m w c (S ∪ T) T) :
    Spaces (S ∪ T) :=
  (unique_changed_subobject hw hg ht hr ha).1.exists.choose

theorem changedSubobject_spec (ha : A ∈ side m w c (S ∪ T) S \ side m w c (S ∪ T) T) :
    WallSubobject w c A (changedSubobject hw hg ht hr ha) :=
  (unique_changed_subobject hw hg ht hr ha).1.exists.choose_spec

theorem jumps_changedSubobject (ha : A ∈ side m w c (S ∪ T) S \ side m w c (S ∪ T) T) :
    jumps (changedSubobject hw hg ht hr ha) = T :=
  (unique_changed_subobject hw hg ht hr ha).2 _ (changedSubobject_spec hw hg ht hr ha)

theorem changedSubobject_comap
    (ha : A ∈ side m w c (S ∪ T) S \ side m w c (S ∪ T) T)
    (hb : B ∈ side m w c (S ∪ T) S \ side m w c (S ∪ T) T)
    (g : ∀ t, Fibre (S ∪ T) t ≃ₗ[ℂ] Fibre (S ∪ T) t)
    (hf : ∀ t i x, g t x ∈ stepSpace (S ∪ T) t i ↔ x ∈ stepSpace (S ∪ T) t i)
    (he : ∀ e x, g false (arrowMap A e x) = arrowMap B e (g true x)) :
    (fun t => (changedSubobject hw hg ht hr hb t).comap (g t).toLinearMap) =
      changedSubobject hw hg ht hr ha :=
  (unique_changed_subobject hw hg ht hr ha).1.unique
    ((changedSubobject_spec hw hg ht hr hb).comap g hf he)
    (changedSubobject_spec hw hg ht hr ha)

end BLMMRPrimitive.Flags
end
