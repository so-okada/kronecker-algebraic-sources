import KroneckerRWGradingDimensions

/-! Projections onto the homogeneous summands in the original vertex spaces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization.Grading
open Module KroneckerFiniteQuiverHom
attribute [local instance] Classical.decEq Classical.propDecidable

variable {V A : Type} {s t : A → V} {d : V → ℕ}
    {R : Representation s t d} {w : A → ℤ} (G : Grading R w)

def piece (v : V) (n : ℤ) : End ℂ (Space (d v)) :=
  (G.part v n).subtype.comp
    ((DirectSum.component ℂ ℤ (fun j => ↥(G.part v j)) n).comp (G.coordinates v).toLinearMap)

theorem piece_mem (v : V) (n : ℤ) (x : Space (d v)) : G.piece v n x ∈ G.part v n :=
  Subtype.property _

theorem piece_on (v : V) (n j : ℤ) (x : Space (d v)) (hx : x ∈ G.part v j) :
    G.piece v n x = if j = n then x else 0 := by
  have he : G.coordinates v x =
      DirectSum.lof ℂ ℤ (fun i => ↥(G.part v i)) j ⟨x,hx⟩ := by
    apply (G.coordinates v).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (DirectSum.coeLinearMap_lof (G.part v) j ⟨x,hx⟩).symm
  rw [piece, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he,
    DirectSum.component.of]
  by_cases hj : j = n
  · subst j
    simp
  · simp [hj]

theorem piece_id (v : V) (n : ℤ) {x : Space (d v)} (hx : x ∈ G.part v n) :
    G.piece v n x = x := by rw [G.piece_on v n n x hx, ite_eq_left rfl]

theorem piece_commute (e : A) (n : ℤ) (x : Space (d (s e))) :
    G.piece (t e) (n+w e) (R.arrow e x) = R.arrow e (G.piece (s e) n x) := by
  have h : (G.piece (t e) (n+w e)).comp (R.arrow e) =
      (R.arrow e).comp (G.piece (s e) n) := by
    apply G.on_parts
    intro j y hy
    rw [LinearMap.comp_apply, LinearMap.comp_apply, G.piece_on _ _ _ _
      (G.homogeneous e j y hy), G.piece_on _ _ _ _ hy]
    by_cases he : j = n <;> simp [he]
  exact LinearMap.congr_fun h x

variable [Fintype V]

theorem part_witness (hn : Normal G.vector) :
    ∃ (v : V) (x : Space (d v)), x ∈ G.part v 0 ∧ x ≠ 0 := by
  obtain ⟨⟨v,n⟩,hv,hn⟩ := hn.1
  change n = 0 at hn
  subst n
  have hb : G.part v 0 ≠ ⊥ := fun he =>
    Finsupp.mem_support_iff.mp hv (Submodule.finrank_eq_zero.mpr he)
  exact ⟨v, Submodule.exists_mem_ne_zero_of_ne_bot hb⟩

theorem piece_outside (v : V) (n : ℤ) (h : (v,n) ∉ G.vector.support) (x : Space (d v)) :
    G.piece v n x = 0 := by
  have he : G.part v n = ⊥ := Submodule.finrank_eq_zero.mp (Finsupp.notMem_support_iff.mp h)
  have hx := G.piece_mem v n x
  rw [he] at hx
  exact hx

end TorusLocalization.Grading
