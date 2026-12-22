import KroneckerRWPlacementIso
import KroneckerRWStabilityDescent
import KroneckerFiniteSupportIsomorphisms
import KroneckerStableMatrixKernelCover

/-! Stability and uniqueness for all choices of coordinates on the fibres. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerFiniteQuiverHom Module
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportIsomorphisms
open KroneckerFiniteSupportStability
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : TypedQuiver} {δ : Q.V → ℕ} {w : Q.A → ℤ} {d : Q.V × ℤ →₀ ℕ}
    {R S : Representation Q.source Q.target δ} {T U : Upstairs Q w d}

theorem upstairs_stable_iff (f : Iso T U) (θ : Q.V → ℤ) :
    FiniteSupportStable d (fun p => θ p.1) T ↔ FiniteSupportStable d (fun p => θ p.1) U := by
  let : Fintype (supportQuiver (cover Q w) d).V :=
    inferInstanceAs (Fintype (SupportVertex d))
  rw [finiteSupportStable_iff_restrict (cover Q w), finiteSupportStable_iff_restrict (cover Q w)]
  exact (restrictIso (cover Q w) d T U f).stable_iff _

variable [Fintype Q.V]

namespace Grading
variable (G : Grading R w)

def basisLayout : Layout G.vector δ := fun v =>
  (DirectSum.congrLinearEquiv (N := Fibre G.vector v) (P := fun n => ↥(G.part v n))
    (fun n => (Module.finBasis ℂ (G.part v n)).equivFun.symm)).trans (G.coordinates v).symm

theorem basisLayout_embed (v : Q.V) (n : ℤ) : G.basisLayout.embed v n = G.incl v n := by
  apply LinearMap.ext
  intro x
  simp only [basisLayout, Layout.embed, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, sum_equiv_lof]
  exact DirectSum.coeLinearMap_lof (G.part v) n
    ((Module.finBasis ℂ (G.part v n)).equivFun.symm x)

def placement : Placement R G.lift where
  coord := G.basisLayout
  arrow e n x := by rw [basisLayout_embed, basisLayout_embed, G.incl_arrow]

theorem placement_part (v : Q.V) (n : ℤ) : G.placement.grading.part v n = G.part v n := by
  change LinearMap.range (G.basisLayout.embed v n) = _
  rw [G.basisLayout_embed,G.range_incl]

end Grading

namespace Placement
variable (P : Placement R T)
include P

theorem vector_eq : P.grading.vector = d := by
  ext ⟨v,n⟩
  change finrank ℂ (LinearMap.range (P.coord.embed v n)) = d (v,n)
  rw [LinearMap.finrank_range_of_inj (P.coord.embed_inj v n)]
  simp [Fibre, Space]

theorem stable_of_parts (G : Grading R w) (he : G.vector = d)
    (hp : ∀ v n, P.grading.part v n = G.part v n) (θ : Q.V → ℤ) :
    FiniteSupportStable d (fun p => θ p.1) T ↔ Stable θ R := by
  subst d
  let f := P.coverIso G.placement (fun v n => (hp v n).trans (G.placement_part v n).symm)
  exact (upstairs_stable_iff f θ).trans (G.lift_stable_iff θ)

theorem stable_iff (θ : Q.V → ℤ) :
    FiniteSupportStable d (fun p => θ p.1) T ↔ Stable θ R :=
  P.stable_of_parts P.grading P.vector_eq (fun _ _ => rfl) θ

theorem unique_grading {θ : Q.V → ℤ} (hR : Stable θ R) (hd : ∃ v, 0 < δ v)
    {d' : Q.V × ℤ →₀ ℕ} {T' : Upstairs Q w d'} (H : Placement R T')
    (hn : Normal d) (hn' : Normal d') : P.grading = H.grading :=
  P.grading.unique_normal hR hd H.grading (P.vector_eq.symm ▸ hn) (H.vector_eq.symm ▸ hn')

theorem unique_vector {θ : Q.V → ℤ} (hR : Stable θ R) (hd : ∃ v, 0 < δ v)
    {d' : Q.V × ℤ →₀ ℕ} {T' : Upstairs Q w d'} (H : Placement R T')
    (hn : Normal d) (hn' : Normal d') : d = d' :=
  P.vector_eq.symm.trans ((congrArg Grading.vector (P.unique_grading hR hd H hn hn')).trans
    H.vector_eq)

theorem iso_iff {θ : Q.V → ℤ} (hS : Stable θ S) (hd : ∃ v, 0 < δ v)
    (H : Placement S U) (hn : Normal d) :
    Nonempty (Iso R S) ↔ Nonempty (Iso T U) := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨f⟩ => ⟨P.baseIso H f⟩⟩
  have he := (P.move f).unique_grading hS hd H hn hn
  exact ⟨(P.move f).coverIso H (fun v n => congrArg (fun g => g.part v n) he)⟩

end Placement
end TorusLocalization
