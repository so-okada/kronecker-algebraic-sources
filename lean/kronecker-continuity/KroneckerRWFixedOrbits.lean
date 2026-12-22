import KroneckerRWOrbitProjection

/-! The fixed points of the weighted action are in bijection with the
disjoint union of the normalized stable cover quotients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open KroneckerPublishedModuli KroneckerAbelianCover KroneckerFiniteQuiverHom
attribute [local instance] Classical.decEq Classical.propDecidable

section
variable {Q : TypedQuiver} [Fintype Q.V] [Fintype Q.A] {θ : Q.V → ℤ}
  {δ : Q.V → ℕ} {w : Q.A → ℤ}

theorem index_unique (hd : ∃ v, 0 < δ v) {i j : Index Q w θ δ}
    (x : gradedSpace Q w θ i.val) (y : gradedSpace Q w θ j.val)
    (h : forgetPoint i x = forgetPoint j y) : i = j := by
  obtain ⟨M,rfl⟩ := exists_family (upstairsDatum i) x
  obtain ⟨N,rfl⟩ := exists_family (upstairsDatum j) y
  rw [forget_project,forget_project,orbit_iso] at h
  obtain ⟨f⟩ := h
  obtain ⟨P⟩ := forget_placement i M
  obtain ⟨H⟩ := forget_placement j N
  exact Subtype.ext ((P.move f).unique_vector (forgetFamily j N).property hd H
    i.property.1 j.property.1)

theorem forget_injective (hd : ∃ v, 0 < δ v) (i : Index Q w θ δ) :
    Function.Injective (forgetPoint i) := by
  intro x y h
  obtain ⟨M,rfl⟩ := exists_family (upstairsDatum i) x
  obtain ⟨N,rfl⟩ := exists_family (upstairsDatum i) y
  rw [forget_project,forget_project,orbit_iso] at h
  obtain ⟨P⟩ := forget_placement i M
  obtain ⟨H⟩ := forget_placement i N
  exact (upstairs_iso i M N).mpr ((P.iso_iff (forgetFamily i N).property hd H i.property.1).mp h)

theorem lift_exists (hd : ∃ v, 0 < δ v) (x : canonical (base Q θ δ))
    (hx : x ∈ fixed (base Q θ δ) w) :
    ∃ (i : Index Q w θ δ) (y : gradedSpace Q w θ i.val), forgetPoint i y = x := by
  obtain ⟨M,rfl⟩ := exists_family (base Q θ δ) x
  obtain ⟨G,hg,_⟩ := (fixed_iff_unique_normal (base Q θ δ) w M hd).mp hx
  let i : Index Q w θ δ := Grading.stableIndex (Q := Q) G M.property hg
  obtain ⟨N,hN⟩ := family_exists i (Grading.lift (Q := Q) G)
    (Grading.lift_stable (Q := Q) G M.property)
  refine ⟨i, quotientMap (upstairsDatum i) N, ?_⟩
  rw [forget_project,orbit_iso]
  obtain ⟨P⟩ := forget_placement i N
  have h : Nonempty (Placement (linear (base Q θ δ) M.val) (extendFamily i N)) := by
    rw [hN]
    exact ⟨Grading.placement (Q := Q) G⟩
  obtain ⟨H⟩ := h
  exact ⟨P.baseIso H ⟨fun _ => LinearEquiv.refl ℂ _, fun _ _ => rfl⟩⟩

end

variable (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A] (w : Q.A → ℤ)
    (θ : Q.V → ℤ) (δ : Q.V → ℕ)

abbrev UnionOfGrades := Σ i : Index Q w θ δ, ↥(gradedSpace Q w θ i.val)

def toFixed (p : UnionOfGrades Q w θ δ) : ↥(fixed (base Q θ δ) w) :=
  ⟨forgetPoint p.1 p.2, forget_fixed p.1 p.2⟩

theorem toFixed_bijective (hd : ∃ v, 0 < δ v) : Function.Bijective (toFixed Q w θ δ) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : forgetPoint i x = forgetPoint j y := congrArg Subtype.val h
    have hi := index_unique hd x y he
    subst j
    exact congrArg (Sigma.mk i) (forget_injective hd i he)
  · rintro ⟨x,hx⟩
    obtain ⟨i,y,hy⟩ := lift_exists hd x hx
    exact ⟨⟨i,y⟩, Subtype.ext hy⟩

def fixedEquiv (hd : ∃ v, 0 < δ v) :
    UnionOfGrades Q w θ δ ≃ ↥(fixed (base Q θ δ) w) :=
  Equiv.ofBijective _ (toFixed_bijective Q w θ δ hd)

end TorusLocalization
