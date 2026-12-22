import KingWalterModelStep

/-! Natural cochain operations over a base that commute with the
differential and kill the unit act trivially on cohomology. The
correction is constructed only through the degree being tested. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

variable {A : TopCat.{0}}

def correctModel (T H : CochainFamily A) : CochainFamily A := fun B f =>
  T B f - (differentialQ B).comp (H B f) - (H B f).comp (differentialQ B)

theorem correct_apply (T H : CochainFamily A) (B : TopCat.{0}) (f : B ⟶ A)
    (c : AllCochains B) :
    correctModel T H B f c = T B f c - differentialQ B (H B f c) -
      H B f (differentialQ B c) := rfl

theorem correct_compatible (T H : CochainFamily A) (ht : modelCompatible T)
    (hh : overNatural H) (hu : ∀ B f, H B f (unitCochain B) = 0) :
    modelCompatible (correctModel T H) := by
  refine ⟨?_,?_,?_⟩
  · intro B C f g c
    rw [correct_apply,correct_apply,map_sub,map_sub,pullC_d,ht.1,hh,hh,pullC_d]
  · intro B f c
    rw [correct_apply,correct_apply,map_sub,map_sub,differentialQ_twice,
      differentialQ_twice,map_zero,sub_zero,sub_zero,ht.2.1]
  · intro B f
    have he : differentialQ B (unitCochain B) = 0 := unit_closed B
    rw [correct_apply,ht.2.2,hu,he,map_zero,map_zero,sub_zero,sub_zero]

theorem correct_below (T H : CochainFamily A) (k : ℕ)
    (ht : belowDegree T k) (hh : belowDegree H k)
    (he : ∀ B f c, H B f (differentialQ B c) k = T B f c k) :
    belowDegree (correctModel T H) (k+1) := by
  intro B f c i hi
  rw [correct_apply,Pi.sub_apply,Pi.sub_apply,d_below i _ (fun j hj => hh B f c j (by omega)),
    sub_zero]
  by_cases h : i = k
  · subst i
    rw [he,sub_self]
  · rw [ht B f c i (by omega),hh B f _ i (by omega),sub_self]

theorem model_vanishing (T : CochainFamily A) (ht : modelCompatible T)
    {B : TopCat.{0}} (f : B ⟶ A) (c : AllCochains B) (hc : differentialQ B c = 0)
    (a : TotalDual B) (ha : RepresentsAll B (T B f c) a) : a = 0 := by
  have aux (k : ℕ) : ∃ R : CochainFamily A, modelCompatible R ∧ belowDegree R k ∧
      RepresentsAll B (R B f c) a := by
    induction k with
    | zero => exact ⟨T,ht,fun _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim,ha⟩
    | succ k ih =>
      obtain ⟨R,hr,hk,har⟩ := ih
      obtain ⟨H,hh,hu,hb,he⟩ := model_step R hr k hk
      refine ⟨correctModel R H,correct_compatible R H hr hh hu,correct_below R H k hk hb he,?_⟩
      apply (represents_iff_cob har).mpr
      refine ⟨-(H B f c),?_⟩
      change differentialQ B (-(H B f c)) = _
      rw [correct_apply,hc,map_zero,sub_zero,map_neg]
      abel
  funext k
  obtain ⟨R,_,hk,har⟩ := aux (k+1)
  exact class_zero_of_cochain_zero har k (hk B f c k (Nat.lt_succ_self _))

end KingWalterExperiment
