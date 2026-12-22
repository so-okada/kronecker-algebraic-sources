import KroneckerRWBlockCoordinates
import KroneckerRWSpectralGrading

/-! Projection of an arbitrary representation on the integer cover. The
choice of direct-sum coordinates is kept explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerFiniteQuiverHom Module
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Upstairs (Q : TypedQuiver) (w : Q.A → ℤ) (d : Q.V × ℤ →₀ ℕ) :=
  Representation (cover Q w).source (cover Q w).target d

namespace Layout
variable {V : Type} {d : V × ℤ →₀ ℕ} {δ : V → ℕ} (F : Layout d δ)

def embed (v : V) (n : ℤ) : Fibre d v n →ₗ[ℂ] Space (δ v) :=
  (F v).toLinearMap.comp (DirectSum.lof ℂ ℤ (Fibre d v) n)

def proj (v : V) (n : ℤ) : Space (δ v) →ₗ[ℂ] Fibre d v n :=
  (DirectSum.component ℂ ℤ (Fibre d v) n).comp (F v).symm.toLinearMap

theorem proj_embed (v : V) (n : ℤ) (x : Fibre d v n) : F.proj v n (F.embed v n x) = x := by
  simp only [proj, embed, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, DirectSum.component.lof_self]

theorem embed_inj (v : V) (n : ℤ) : Function.Injective (F.embed v n) :=
  Function.LeftInverse.injective (F.proj_embed v n)

theorem independent (v : V) : iSupIndep (fun n => LinearMap.range (F.embed v n)) := by
  intro n
  have h : (⨆ j, ⨆ (_ : j ≠ n), LinearMap.range (F.embed v j)) ≤
      LinearMap.ker (F.proj v n) := by
    refine iSup₂_le ?_
    rintro j hj _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    simp only [proj, embed, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, DirectSum.component.of, dite_eq_right hj]
  apply Disjoint.mono_right h
  apply disjoint_iff_inf_le.mpr
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  have hx' : F.proj v n (F.embed v n x) = 0 := hx
  rw [proj_embed] at hx'
  simp [hx']

theorem total (v : V) : (⨆ n, LinearMap.range (F.embed v n)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨y,rfl⟩ := (F v).surjective x
  induction y using DirectSum.induction_on with
  | zero => simp
  | of n x =>
    exact Submodule.mem_iSup_of_mem n (show F.embed v n x ∈ LinearMap.range (F.embed v n) from ⟨x,rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
end Layout

variable {Q : TypedQuiver} {δ : Q.V → ℕ} {w : Q.A → ℤ} {d : Q.V × ℤ →₀ ℕ}
  (F : Layout d δ) (T : Upstairs Q w d)

def collapse : Representation Q.source Q.target δ where
  arrow e := (DirectSum.toModule ℂ ℤ _ (fun n =>
    (F.embed (Q.target e) (n+w e)).comp (T.arrow (e,n)))).comp (F (Q.source e)).symm.toLinearMap

theorem collapse_arrow (e : Q.A) (n : ℤ) (x : Fibre d (Q.source e) n) :
    (collapse F T).arrow e (F.embed (Q.source e) n x) =
      F.embed (Q.target e) (n+w e) (T.arrow (e,n) x) := by
  simp only [collapse, Layout.embed, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, DirectSum.toModule_lof]

/-- An identification of the sums of the degree spaces with the base
spaces that intertwines all arrow maps. -/
structure Placement (R : Representation Q.source Q.target δ) (U : Upstairs Q w d) where
  coord : Layout d δ
  arrow : ∀ e n (x : Fibre d (Q.source e) n),
    R.arrow e (coord.embed (Q.source e) n x) =
      coord.embed (Q.target e) (n+w e) (U.arrow (e,n) x)

def projected : Placement (collapse F T) T := ⟨F, collapse_arrow F T⟩

namespace Placement
variable {R S : Representation Q.source Q.target δ} {T : Upstairs Q w d}
    (P : Placement R T)

def grading : Grading R w where
  part v n := LinearMap.range (P.coord.embed v n)
  independent := P.coord.independent
  total := P.coord.total
  homogeneous := by
    rintro e n _ ⟨x,rfl⟩
    exact ⟨_,(P.arrow e n x).symm⟩

def move (f : Iso R S) : Placement S T where
  coord v := (P.coord v).trans (f.map v)
  arrow e n x := (f.commutes e (P.coord.embed (Q.source e) n x)).symm.trans
    (congrArg (f.map (Q.target e)) (P.arrow e n x))

end Placement
end TorusLocalization
