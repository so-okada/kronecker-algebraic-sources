import KroneckerRWBlockProjection

/-! Changing bases on the integer cover and on the base quiver. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerFiniteQuiverHom Module
attribute [local instance] Classical.decEq Classical.propDecidable

theorem sum_equiv_lof {N P : ℤ → Type}
    [∀ n, AddCommGroup (N n)] [∀ n, Module ℂ (N n)]
    [∀ n, AddCommGroup (P n)] [∀ n, Module ℂ (P n)]
    (f : ∀ n, N n ≃ₗ[ℂ] P n) (i : ℤ) (x : N i) :
    DirectSum.congrLinearEquiv f (DirectSum.lof ℂ ℤ N i x) =
      DirectSum.lof ℂ ℤ P i (f i x) :=
  DirectSum.map_of (fun n => (f n).toAddEquiv.toAddMonoidHom) i x

namespace Placement
variable {Q : TypedQuiver} {δ : Q.V → ℕ} {w : Q.A → ℤ} {d : Q.V × ℤ →₀ ℕ}
  {R S : Representation Q.source Q.target δ} {T U : Upstairs Q w d}

section
variable (P : Placement R T) (H : Placement S U) (f : Iso T U)

def combine (v : Q.V) : Space (δ v) ≃ₗ[ℂ] Space (δ v) :=
  ((P.coord v).symm.trans (DirectSum.congrLinearEquiv
    (fun n => f.map (v,n)))).trans (H.coord v)

theorem combine_embed (v : Q.V) (n : ℤ) (x : Fibre d v n) :
    P.combine H f v (P.coord.embed v n x) = H.coord.embed v n (f.map (v,n) x) := by
  simp only [combine, Layout.embed, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, sum_equiv_lof]

def baseIso : Iso R S where
  map := P.combine H f
  commutes := by
    intro e x
    obtain ⟨y,rfl⟩ := (P.coord (Q.source e)).surjective x
    induction y using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      change P.combine H f _ (R.arrow e (P.coord.embed _ n x)) =
        S.arrow e (P.combine H f _ (P.coord.embed _ n x))
      rw [P.arrow, combine_embed, combine_embed, H.arrow]
      exact congrArg (H.coord.embed (Q.target e) (n+w e)) (f.commutes (e,n) x)
    | add x y hx hy => simp only [map_add, hx, hy]

end

section
variable (P : Placement R T) (H : Placement R U)
  (he : ∀ v n, P.grading.part v n = H.grading.part v n)
include he

theorem embed_change (v : Q.V) (n : ℤ) (x : Fibre d v n) :
    H.coord.embed v n (H.coord.proj v n (P.coord.embed v n x)) = P.coord.embed v n x := by
  have hm : P.coord.embed v n x ∈ H.grading.part v n := (he v n) ▸
    (show P.coord.embed v n x ∈ P.grading.part v n from ⟨x,rfl⟩)
  obtain ⟨y,hy⟩ := hm
  rw [← hy,H.coord.proj_embed]

def basisChange (v : Q.V) (n : ℤ) : Fibre d v n ≃ₗ[ℂ] Fibre d v n where
  toLinearMap := (H.coord.proj v n).comp (P.coord.embed v n)
  invFun x := P.coord.proj v n (H.coord.embed v n x)
  left_inv x := (congrArg (P.coord.proj v n) (P.embed_change H he v n x)).trans
    (P.coord.proj_embed v n x)
  right_inv x := (congrArg (H.coord.proj v n)
    (H.embed_change P (fun u i => (he u i).symm) v n x)).trans (H.coord.proj_embed v n x)

def coverIso : Iso T U where
  map v := P.basisChange H he v.1 v.2
  commutes := by
    rintro ⟨e,n⟩ x
    apply H.coord.embed_inj (Q.target e) (n+w e)
    change H.coord.embed _ _ (H.coord.proj _ _ (P.coord.embed _ _ (T.arrow (e,n) x))) =
      H.coord.embed _ _ (U.arrow (e,n) (H.coord.proj _ _ (P.coord.embed _ _ x)))
    rw [P.embed_change H he, ← P.arrow, ← H.arrow, P.embed_change H he]

end
end Placement
end TorusLocalization
