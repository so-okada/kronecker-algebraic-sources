import KroneckerRWDegreeProjectors

/-! Homogeneous equations for the projectors, with a common scale. They
have no nonzero solution at scale zero on the stable fixed locus. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open Module KroneckerFiniteQuiverHom
attribute [local instance] Classical.decEq Classical.propDecidable

variable {V A : Type} {s t : A → V} {d : V → ℕ} {R : Representation s t d} {w : A → ℤ}

structure ProjectorEquations (R : Representation s t d) (w : A → ℤ) (b : ℂ)
    (P : ∀ v, ℤ → End ℂ (Space (d v))) : Prop where
  commute : ∀ e n x, P (t e) (n+w e) (R.arrow e x) = R.arrow e (P (s e) n x)
  product : ∀ v i j x, P v i (P v j x) = if j = i then b • P v j x else 0
  negative : ∀ v n, n < 0 → ∀ x, P v n x = 0

theorem Grading.equations [Fintype V] (G : Grading R w) (hn : Normal G.vector) (b : ℂ) :
    ProjectorEquations R w b (fun v n => b • G.piece v n) where
  commute e n x := by simp only [LinearMap.smul_apply, G.piece_commute, map_smul]
  product v i j x := by
    simp only [LinearMap.smul_apply, map_smul,G.piece_on v i j _ (G.piece_mem v j x)]
    split <;> simp
  negative v n h x := by
    have ho : (v,n) ∉ G.vector.support := fun hv => h.not_ge (hn.2 _ hv)
    rw [LinearMap.smul_apply, G.piece_outside _ _ ho, smul_zero]

namespace ProjectorEquations
variable {P : ∀ v, ℤ → End ℂ (Space (d v))} {b : ℂ}
  (E : ProjectorEquations R w b P) (G : Grading R w)

def shiftedMap (r : ℤ) (v : V) : End ℂ (Space (d v)) :=
  (DirectSum.toModule ℂ ℤ _ (fun n => (P v (n+r)).comp (G.part v n).subtype)).comp
    (G.coordinates v).toLinearMap

theorem shifted_on (r : ℤ) (v : V) (n : ℤ) (x : Space (d v)) (hx : x ∈ G.part v n) :
    shiftedMap (P := P) G r v x = P v (n+r) x := by
  have he : G.coordinates v x =
      DirectSum.lof ℂ ℤ (fun i => ↥(G.part v i)) n ⟨x,hx⟩ := by
    apply (G.coordinates v).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (DirectSum.coeLinearMap_lof (G.part v) n ⟨x,hx⟩).symm
  rw [shiftedMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he,DirectSum.toModule_lof]
  rfl

def shifted (r : ℤ) : Morphism R R where
  map := shiftedMap (P := P) G r
  commutes := by
    intro e x
    have h : (shiftedMap (P := P) G r (t e)).comp (R.arrow e) =
        (R.arrow e).comp (shiftedMap (P := P) G r (s e)) := by
      apply G.on_parts
      intro n y hy
      rw [LinearMap.comp_apply, LinearMap.comp_apply, shifted_on G r _ _ _
        (G.homogeneous e n y hy), shifted_on G r _ _ _ hy, add_right_comm n (w e) r, E.commute]
    exact LinearMap.congr_fun h x

variable [Fintype V] {θ : V → ℤ} (hR : Stable θ R) (hn : Normal G.vector)
include E hR hn

theorem scalar_on (r : ℤ) :
    ∃ c : ℂ, (∀ v n (x : Space (d v)), x ∈ G.part v n → P v (n+r) x = c • x) ∧
      (c = 0 ∨ c = b) ∧ (r < 0 → c = 0) := by
  obtain ⟨u,y,hy,hy0⟩ := G.part_witness hn
  have hd : 0 < d u := by
    by_contra! h
    apply hy0
    funext i
    exact Fin.elim0 ((Nat.eq_zero_of_le_zero h) ▸ i)
  obtain ⟨c,hc⟩ := stable_endomorphism_scalar hR ⟨u,hd⟩ (E.shifted G r)
  have ht (v : V) (n : ℤ) (x : Space (d v)) (hx : x ∈ G.part v n) :
      P v (n+r) x = c • x :=
    (shifted_on (P := P) G r v n x hx).symm.trans (LinearMap.congr_fun (hc v) x)
  have hh := ht u 0 y hy
  rw [zero_add] at hh
  refine ⟨c,ht,?_,?_⟩
  · have he := E.product u r r y
    rw [ite_eq_left rfl,hh,map_smul,hh,smul_smul,smul_smul] at he
    have hm : c*c = b*c := smul_left_injective ℂ hy0 he
    by_cases hz : c = 0
    · exact Or.inl hz
    · exact Or.inr (mul_right_cancel₀ hz hm)
  · intro hr
    exact (smul_eq_zero.mp (hh.symm.trans (E.negative u r hr y))).resolve_right hy0

theorem at_zero (hb : b = 0) (v : V) (i : ℤ) : P v i = 0 := by
  apply G.on_parts
  intro n x hx
  obtain ⟨c,hc,he,_⟩ := E.scalar_on G hR hn (i-n)
  have hz : c = 0 := he.elim id (fun h => h.trans hb)
  have h := hc v n x hx
  rwa [show n+(i-n) = i by omega, hz, zero_smul] at h

theorem canonical (hb : b ≠ 0) (h0 : ∃ v, P v 0 ≠ 0) (v : V) (i : ℤ) :
    P v i = b • G.piece v i := by
  obtain ⟨c,hc,he,_⟩ := E.scalar_on G hR hn 0
  have hc' : c = b := by
    apply he.resolve_left
    intro hz
    obtain ⟨u,hu⟩ := h0
    apply hu
    apply G.on_parts
    intro n x hx
    rcases lt_trichotomy n 0 with h|rfl|h
    · have hx' : x = 0 := by
        have ho : (u,n) ∉ G.vector.support := fun hp => h.not_ge (hn.2 _ hp)
        exact (G.piece_id u n hx).symm.trans (G.piece_outside u n ho x)
      rw [hx',map_zero,map_zero]
    · simpa only [zero_add,hz,zero_smul,LinearMap.zero_apply] using hc u 0 x hx
    · obtain ⟨a,ha,_,hn'⟩ := E.scalar_on G hR hn (-n)
      simpa only [add_neg_cancel,hn' (by omega),zero_smul,LinearMap.zero_apply] using ha u n x hx
  apply G.on_parts
  intro n x hx
  have hy := hc v n x hx
  rw [add_zero,hc'] at hy
  rw [LinearMap.smul_apply,G.piece_on v i n x hx]
  by_cases hi : n = i
  · rw [ite_eq_left hi,← hi,hy]
  · rw [ite_eq_right hi,smul_zero]
    have h := E.product v i n x
    rw [ite_eq_right hi,hy,map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hb

end ProjectorEquations
end TorusLocalization
