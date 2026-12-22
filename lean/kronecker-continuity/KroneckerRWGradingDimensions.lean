import KroneckerRWGradingUniqueness
import KroneckerRWWeightedCover
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A grading on the original vector spaces has finite support. Its
multiplicity vector projects to the original dimensions and normalization
removes precisely the common translation ambiguity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace TorusLocalization.Grading
open Module KroneckerFiniteQuiverHom
attribute [local instance] Classical.propDecidable Classical.decEq

variable {V A : Type} [Fintype V] {s t : A → V} {d : V → ℕ}
    {R : Representation s t d} {w : A → ℤ} (G : Grading R w)

def degrees : Finset ℤ :=
  Finset.univ.biUnion fun v =>
    (WellFoundedGT.finite_ne_bot_of_iSupIndep (G.independent v)).toFinset

theorem occupied (v : V) (n : ℤ) (h : G.part v n ≠ ⊥) : n ∈ G.degrees :=
  Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simpa using h⟩

theorem total_degrees (v : V) : (⨆ n : ↥G.degrees, G.part v n.val) = ⊤ := by
  apply top_unique
  rw [← G.total v]
  refine iSup_le fun n => ?_
  by_cases h : G.part v n = ⊥
  · rw [h]
    exact bot_le
  · exact le_iSup (fun j : ↥G.degrees => G.part v j.val) ⟨n,G.occupied v n h⟩

theorem sum_finrank (v : V) : ∑ n ∈ G.degrees, finrank ℂ (G.part v n) = d v := by
  let U := fun n : ↥G.degrees => G.part v n.val
  have hi : iSupIndep U := (G.independent v).comp (f := Subtype.val) Subtype.val_injective
  have h : DirectSum.IsInternal U :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi (G.total_degrees v)
  have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h).finrank_eq
  rw [Module.finrank_directSum] at he
  rw [← Finset.sum_attach]
  simpa only [Finset.univ_eq_attach, U, Space, Module.finrank_pi, Fintype.card_fin] using he

def vector : V × ℤ →₀ ℕ :=
  Finsupp.onFinset (Finset.univ ×ˢ G.degrees)
    (fun p => finrank ℂ (G.part p.1 p.2)) (by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, G.occupied _ _
        (fun h => hp (Submodule.finrank_eq_zero.mpr h))⟩)

@[simp] theorem vector_apply (v : V) (n : ℤ) :
    G.vector (v,n) = finrank ℂ (G.part v n) := rfl

theorem pushforward (v : V) : G.vector.mapDomain Prod.fst v = d v := by
  have hs : G.vector.support ⊆ Finset.univ ×ˢ G.degrees := Finsupp.support_onFinset_subset
  rw [Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset G.vector hs _
    (by intro i _; simp), Finset.sum_product]
  simp [Finsupp.single_apply, G.sum_finrank]

theorem vector_ne (hd : ∃ v, 0 < d v) : G.vector ≠ 0 := by
  obtain ⟨v,hv⟩ := hd
  intro hz
  have he := G.pushforward v
  rw [hz, Finsupp.mapDomain_zero] at he
  exact hv.ne' he.symm

def regrade (r : ℤ) : Grading R w where
  part v n := G.part v (n-r)
  independent v := (G.independent v).comp (f := fun n => n-r)
    (fun i j (h : i-r = j-r) => by omega)
  total v := by
    apply top_unique
    rw [← G.total v]
    refine iSup_le fun n => le_iSup_of_le (n+r) ?_
    rw [add_sub_cancel_right]
  homogeneous e n x hx := by
    rw [show n+w e-r = n-r+w e by omega]
    exact G.homogeneous e _ x hx

theorem vector_regrade (r : ℤ) : (G.regrade r).vector = G.vector.mapDomain (shift r) := by
  ext p
  rcases p with ⟨v,n⟩
  have he : (v,n) = shift r (v,n-r) := Prod.ext rfl (sub_add_cancel _ _).symm
  exact (Finsupp.mapDomain_apply_of_injective (shift_inj r) G.vector (v,n-r)).symm.trans
    (congrArg (fun p => G.vector.mapDomain (shift r) p) he.symm)

include G in
theorem exists_normal (hd : ∃ v, 0 < d v) : ∃ H : Grading R w, Normal H.vector := by
  obtain ⟨r,hr,_⟩ := normalize G.vector (G.vector_ne hd)
  exact ⟨G.regrade r, by rwa [vector_regrade]⟩

theorem unique_normal {θ : V → ℤ} (hR : Stable θ R) (hd : ∃ v, 0 < d v)
    (H : Grading R w) (hg : Normal G.vector) (hh : Normal H.vector) : G = H := by
  obtain ⟨r,hr⟩ := translation hR hd G H
  have hpart : (G.regrade r).part = H.part := by
    funext v n
    exact (hr v (n-r)).trans (congrArg (H.part v) (sub_add_cancel _ _))
  have extG : ∀ U W : Grading R w, U.part = W.part → U = W := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    cases h
    rfl
  have he := extG _ _ hpart
  have hn : Normal (G.vector.mapDomain (shift r)) := by rw [← vector_regrade,he]; exact hh
  have h0 : Normal (G.vector.mapDomain (shift 0)) := by
    have he0 : shift (V := V) 0 = id := by funext v; simp [shift]
    rw [he0, Finsupp.mapDomain_id]
    exact hg
  have hz := (normalize G.vector (G.vector_ne hd)).unique hn h0
  subst r
  apply extG
  funext v n
  simpa using hr v n

end TorusLocalization.Grading

namespace TorusLocalization
open KroneckerPublishedModuli

theorem fixed_iff_unique_normal (D : Datum) (w : D.A → ℤ)
    (M : St D) (hd : ∃ v, 0 < D.dimension v) :
    quotientMap D M ∈ fixed D w ↔
      ∃! G : Grading (linear D M.val) w, Normal G.vector := by
  constructor
  · intro h
    obtain ⟨G⟩ := (fixed_iff_graded D w M hd).mp h
    obtain ⟨H,hH⟩ := G.exists_normal hd
    exact ⟨H,hH,fun U hU => U.unique_normal M.property hd H hU hH⟩
  · rintro ⟨G,_,_⟩
    exact grading_fixed D w M G

end TorusLocalization
