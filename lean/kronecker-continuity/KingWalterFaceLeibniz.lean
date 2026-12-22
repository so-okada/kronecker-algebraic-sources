import KingWalterFaceBoundary

/-! The two copies of the cut between vertices a and a+1 occur with
opposite signs. Summing over cuts gives the total cochain product rule. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable (X : TopCat.{0})

theorem simplex_cobQ (c : AllCochains X) {n : ℕ} (σ : simplicesQ X (n+1)) :
    simplexValue X (cobQ X c) σ =
      ∑ i : Fin (n+2), (-1 : ℚ)^i.val *
        simplexValue X c ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) := by
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((TopCat.toSSet.obj X).ιChainComplex_d (R := rationalCoefficients) σ)) (1 : ℚ)
  change c n ((generatorQ X σ ≫ (ratChains X).d (n+1) n).hom (1 : ℚ)) = _
  unfold generatorQ ratChains
  rw [e]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, map_sum, map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rfl

def faceTerm (c d : AllCochains X) {n : ℕ} (σ : simplicesQ X n) (i : Fin (n+1)) : ℚ :=
  simplexValue X c ((TopCat.toSSet.obj X).map (frontFace i).op σ) *
  simplexValue X d ((TopCat.toSSet.obj X).map (backFace i).op σ)

theorem term_cut (c d : AllCochains X) {n a b : ℕ} (σ : simplicesQ X n)
    (i : Fin (n+1)) (ha : i.val = a) (hb : n = a+b) :
    faceTerm X c d σ i =
      simplexValue X c ((TopCat.toSSet.obj X).map (intervalFace n 0 a (by omega)).op σ) *
      simplexValue X d ((TopCat.toSSet.obj X).map (intervalFace n a b (by omega)).op σ) := by
  subst a
  have he : b = n - i.val := by omega
  subst b
  have hf : frontFace i = intervalFace n 0 i.val (by omega) := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    apply Fin.ext
    exact (Nat.zero_add j.val).symm
  unfold faceTerm
  rw [hf]
  rfl

theorem simplex_double {n k l : ℕ} (σ : simplicesQ X n)
    (f : ⦋k⦌ ⟶ ⦋n⦌) (g : ⦋l⦌ ⟶ ⦋k⦌) :
    (TopCat.toSSet.obj X).map g.op ((TopCat.toSSet.obj X).map f.op σ) =
      (TopCat.toSSet.obj X).map (g ≫ f).op σ := by
  rw [op_comp,Functor.map_comp]
  rfl

theorem face_row (c d : AllCochains X) {n a b : ℕ} (σ : simplicesQ X (n+1))
    (i : Fin (n+1)) (ha : i.val = a) (h : n = a+b) :
    (∑ j : Fin (n+2), (-1 : ℚ)^j.val *
      faceTerm X c d ((TopCat.toSSet.obj X).map (SimplexCategory.δ j).op σ) i) =
    faceTerm X (cobQ X c) d σ i.succ + faceTerm X (signQ X c) (cobQ X d) σ i.castSucc := by
  rw [term_cut X _ _ σ i.succ (a := a+1) (b := b) (congrArg Nat.succ ha) (show n+1 = a+1+b by omega),
      term_cut X _ _ σ i.castSucc (a := a) (b := b+1) ha (show n+1 = a+(b+1) by omega),
      simplex_cobQ, simplex_signQ, simplex_cobQ,
      @sum_cut (n+2) (a+1) (b+1) (show n+2 = a+1+(b+1) by omega)]
  conv_rhs =>
    lhs
    lhs
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    rhs
    rhs
    rw [Fin.sum_univ_succ]
  rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  simp only [simplex_double, cut_front h, cut_back h, Fin.val_last, Fin.val_zero, pow_zero,
    one_mul, pow_succ (-1 : ℚ) a]
  rw [show ∀ r s t u : ℚ, (r+s)+(t+u) = (r+u)+(s+t) by intros; ring]
  have aux (r s : ℚ) : ((-1 : ℚ)^a * -1 * r) * s + ((-1 : ℚ)^a * r) * s = 0 := by ring
  rw [aux, add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [term_cut X _ _ _ i ha h, simplex_double, simplex_double, early_front h j, early_back h j]
    simp only [Fin.val_castSucc, mul_assoc]
  · apply Finset.sum_congr rfl
    intro j _
    rw [term_cut X _ _ _ i ha h, simplex_double, simplex_double, late_front h j, late_back h j]
    simp only [Fin.val_succ]
    rw [show a+1+j.val = a+(j.val+1) by omega, pow_add]
    ring

theorem face_leibniz (c d : AllCochains X) :
    cobQ X (faceProduct X c d) =
      faceProduct X (cobQ X c) d + faceProduct X (signQ X c) (cobQ X d) := by
  apply simplex_extQ
  intro n σ
  change simplexValue X _ σ = simplexValue X (faceProduct X (cobQ X c) d) σ +
    simplexValue X (faceProduct X (signQ X c) (cobQ X d)) σ
  rw [simplex_faceProduct,simplex_faceProduct]
  cases n with
  | zero =>
    simp [faceValue, simplexValue, cobQ]
  | succ n =>
    rw [simplex_cobQ]
    simp only [simplex_faceProduct]
    change (∑ j : Fin (n+2), (-1 : ℚ)^j.val * ∑ i : Fin (n+1),
      faceTerm X c d ((TopCat.toSSet.obj X).map (SimplexCategory.δ j).op σ) i) =
      (∑ i, faceTerm X (cobQ X c) d σ i) + ∑ i, faceTerm X (signQ X c) (cobQ X d) σ i
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Fin.sum_univ_succ (faceTerm X (cobQ X c) d σ),
      Fin.sum_univ_castSucc (faceTerm X (signQ X c) (cobQ X d) σ)]
    have h₀ : faceTerm X (cobQ X c) d σ 0 = 0 := zero_mul _
    have h₁ : faceTerm X (signQ X c) (cobQ X d) σ (Fin.last (n+1)) = 0 := by
      rw [term_cut X _ _ σ _ (a := n+1) (b := 0) rfl rfl]
      exact mul_zero _
    rw [h₀,h₁,zero_add,add_zero,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact face_row X c d σ i (b := n-i.val) rfl (by omega)

end KingWalterExperiment
