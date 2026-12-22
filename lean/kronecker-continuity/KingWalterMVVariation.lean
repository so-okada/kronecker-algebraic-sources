import KingWalterMVNatural

/-! When two maps agree on the second open, their difference is
carried by the first. A signed map of Mayer–Vietoris complexes retains
the boundary contributed by the common restriction on the overlap. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem variation_pushout {C : Type*} [Category* C] [Abelian C]
    {W X Y Z W' X' Y' Z' T : C}
    {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}
    {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {r' : X' ⟶ Z'} {s' : Y' ⟶ Z'}
    (p : IsPushout f g r s) (q : IsPushout f' g' r' s')
    (a : W ⟶ W') (b : X ⟶ X') (c : X ⟶ Y') (u : Z ⟶ T) (v : Z' ⟶ T)
    (hf : a ≫ f' = f ≫ b) (hg : a ≫ g' = f ≫ c)
    (hr : r ≫ u = (b ≫ r' ≫ v) - (c ≫ s' ≫ v)) (hs : s ≫ u = 0) :
    ∃ φ : DifferentialGeometry.ShortComplex.pushoutShortComplex p ⟶
        DifferentialGeometry.ShortComplex.pushoutShortComplex q,
      φ.τ₁ = a ∧ φ.τ₃ ≫ v = u := by
  let l := (b ≫ r') - (c ≫ s')
  have hw : f ≫ l = g ≫ (0 : Y ⟶ Z') := by
    unfold l
    rw [Preadditive.comp_sub,← Category.assoc,← hf,Category.assoc,
      ← Category.assoc f c,← hg,Category.assoc,q.w,sub_self,comp_zero]
  let d := p.desc l 0 hw
  have h₁ : r ≫ d = l := p.inl_desc _ _ _
  have h₂ : s ≫ d = 0 := p.inr_desc _ _ _
  have h₃ : d ≫ v = u := by
    apply p.hom_ext
    · rw [← Category.assoc,h₁,hr]
      unfold l
      rw [Preadditive.sub_comp,Category.assoc,Category.assoc]
    · rw [← Category.assoc,h₂,zero_comp,hs]
  let m : X ⊞ Y ⟶ X' ⊞ Y' := biprod.desc (biprod.lift b (-c)) 0
  refine ⟨ShortComplex.homMk a m d ?_ ?_,rfl,h₃⟩
  · change a ≫ biprod.lift f' (-g') = biprod.lift f (-g) ≫ m
    unfold m
    rw [biprod.lift_desc,comp_zero,add_zero]
    apply biprod.hom_ext
    · rw [Category.assoc,biprod.lift_fst,Category.assoc,biprod.lift_fst,hf]
    · rw [Category.assoc,biprod.lift_snd,Category.assoc,biprod.lift_snd,
        Preadditive.comp_neg,Preadditive.comp_neg,hg]
  · change m ≫ biprod.desc r' s' = biprod.desc r s ≫ d
    unfold m
    apply biprod.hom_ext'
    · rw [← Category.assoc,biprod.inl_desc,biprod.lift_desc,Preadditive.neg_comp,
        ← Category.assoc,biprod.inl_desc,h₁]
      exact (sub_eq_add_neg _ _).symm
    · rw [← Category.assoc,biprod.inr_desc,zero_comp,← Category.assoc,biprod.inr_desc,h₂]

end KingWalterExperiment
