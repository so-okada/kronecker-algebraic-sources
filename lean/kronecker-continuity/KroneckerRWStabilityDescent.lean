import KroneckerRWLeadingComponents
import KroneckerRWStableLift

/-! Every ungraded subrepresentation has a homogeneous degeneration
of the same vertex dimensions. This gives stability in both directions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization.Grading
open Module KroneckerFiniteQuiverHom KroneckerAbelianCover
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportStability
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : TypedQuiver} [Fintype Q.V] {d : Q.V → ℕ}
    {R : Representation Q.source Q.target d} {w : Q.A → ℤ}
    (G : Grading R w)

theorem range_incl (v : Q.V) (n : ℤ) :
    LinearMap.range (G.incl v n) = G.part v n := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ((Module.finBasis ℂ (G.part v n)).equivFun.symm x).property
  · intro x hx
    refine ⟨(Module.finBasis ℂ (G.part v n)).equivFun ⟨x,hx⟩, ?_⟩
    simp [incl]

def initial (U : Subrep R) : Subrep G.lift where
  space p := (U.space p.1 ⊔ G.below p.1 p.2).comap (G.incl p.1 p.2)
  invariant := by
    rintro ⟨e,n⟩ x hx
    change G.incl (Q.source e) n x ∈ U.space (Q.source e) ⊔ G.below (Q.source e) n at hx
    change G.incl (Q.target e) (n+w e) (G.lift.arrow (e,n) x) ∈
      U.space (Q.target e) ⊔ G.below (Q.target e) (n+w e)
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
    rw [G.incl_arrow, ← he, map_add]
    exact Submodule.mem_sup.mpr ⟨_,U.invariant e y hy,_,G.below_arrow e n z hz,rfl⟩

theorem initial_rank (U : Subrep R) (v : Q.V) (n : ℤ) :
    finrank ℂ ((G.initial U).space (v,n)) = finrank ℂ (G.leading v (U.space v) n) := by
  have he := Submodule.equivMapOfInjective (G.incl v n) (G.incl_inj v n)
    ((U.space v ⊔ G.below v n).comap (G.incl v n))
  refine he.finrank_eq.trans ?_
  rw [Submodule.map_comap_eq, G.range_incl]
  rfl

theorem initial_preserves (U : Subrep R) (v : Q.V) :
    finrank ℂ ((G.assemble (G.initial U)).space v) = finrank ℂ (U.space v) := by
  rw [assembled_rank]
  simp only [G.initial_rank,G.rank_leading]

theorem lift_stable_iff (θ : Q.V → ℤ) :
    FiniteSupportStable G.vector (fun p => θ p.1) G.lift ↔ Stable θ R := by
  refine ⟨fun h => ?_, G.lift_stable⟩
  have hb := h.1
  rw [supportBalance, G.sum_support (fun p => θ p.1 * (G.vector p : ℤ))
    (fun p hp => by simp [hp])] at hb
  simp only [vector_apply, ← Finset.mul_sum, ← Nat.cast_sum, G.sum_finrank] at hb
  refine ⟨hb, ?_⟩
  intro U hn hp
  have hh := h.2 (G.initial U)
  rw [G.size_eq,G.total_eq,G.weight_eq] at hh
  simp only [size,weight,G.initial_preserves] at hh
  exact hh hn hp

end TorusLocalization.Grading
