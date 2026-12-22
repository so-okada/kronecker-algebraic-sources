import KingWalterCochainDescent

/-! Contiguous faces and deletion of a vertex on either side of a cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

def intervalFace (n a k : ℕ) (h : a + k ≤ n) : ⦋k⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun j => ⟨a + j.val, by omega⟩
      monotone' := by intro i j hij; exact Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp hij) _) }

theorem skip_val {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  split
  · next h => rw [Fin.succAbove_of_castSucc_lt i j (show j.castSucc < i from h)]; rfl
  · next h => rw [Fin.succAbove_of_le_castSucc i j (show i ≤ j.castSucc from le_of_not_gt h)]; rfl

theorem sum_cut {n a b : ℕ} (h : n = a+b) (f : Fin n → ℚ) :
    ∑ i, f i = (∑ i : Fin a, f ⟨i.val,by omega⟩) + ∑ i : Fin b, f ⟨a+i.val,by omega⟩ := by
  subst n
  exact Fin.sum_univ_add f

variable {n a b : ℕ} (h : n = a+b)

include h in
theorem early_front (i : Fin (a+1)) :
    intervalFace n 0 a (by omega) ≫ SimplexCategory.δ (⟨i.val, by omega⟩ : Fin (n+2)) =
      SimplexCategory.δ i.castSucc ≫ intervalFace (n+1) 0 (a+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change Fin (a+1) at j
  apply Fin.ext
  change (Fin.succAbove (⟨i.val, by omega⟩ : Fin (n+2))
    (⟨0 + (j : Fin (a+1)).val, by omega⟩ : Fin (n+1))).val =
      0 + (Fin.succAbove i.castSucc j).val
  simp only [skip_val, Fin.val_castSucc]
  split_ifs <;> omega

include h in
theorem early_back (i : Fin (a+1)) :
    intervalFace n a b (by omega) ≫ SimplexCategory.δ (⟨i.val, by omega⟩ : Fin (n+2)) =
      intervalFace (n+1) (a+1) b (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change Fin (b+1) at j
  apply Fin.ext
  change (Fin.succAbove (⟨i.val, by omega⟩ : Fin (n+2))
    (⟨a + (j : Fin (b+1)).val, by omega⟩ : Fin (n+1))).val =
      (a+1) + j.val
  simp only [skip_val]
  split_ifs <;> omega

include h in
theorem late_front (i : Fin (b+1)) :
    intervalFace n 0 a (by omega) ≫ SimplexCategory.δ (⟨a+1+i.val, by omega⟩ : Fin (n+2)) =
      intervalFace (n+1) 0 a (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change Fin (a+1) at j
  apply Fin.ext
  change (Fin.succAbove (⟨a+1+i.val, by omega⟩ : Fin (n+2))
    (⟨0 + (j : Fin (a+1)).val, by omega⟩ : Fin (n+1))).val =
      0 + j.val
  simp only [skip_val]
  split_ifs <;> omega

include h in
theorem late_back (i : Fin (b+1)) :
    intervalFace n a b (by omega) ≫ SimplexCategory.δ (⟨a+1+i.val, by omega⟩ : Fin (n+2)) =
      SimplexCategory.δ i.succ ≫ intervalFace (n+1) a (b+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change Fin (b+1) at j
  apply Fin.ext
  change (Fin.succAbove (⟨a+1+i.val, by omega⟩ : Fin (n+2))
    (⟨a + (j : Fin (b+1)).val, by omega⟩ : Fin (n+1))).val =
      a + (Fin.succAbove i.succ j).val
  simp only [skip_val, Fin.val_succ]
  split_ifs <;> omega

include h in
theorem cut_front :
    SimplexCategory.δ (Fin.last (a+1)) ≫ intervalFace (n+1) 0 (a+1) (by omega) =
      intervalFace (n+1) 0 a (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change Fin (a+1) at j
  apply Fin.ext
  change 0 + ((Fin.last (a+1)).succAbove (j : Fin (a+1))).val = 0 + j.val
  rw [skip_val, ite_eq_left (show j.val < (Fin.last (a+1)).val from j.isLt)]

include h in
theorem cut_back :
    SimplexCategory.δ (0 : Fin (b+2)) ≫ intervalFace (n+1) a (b+1) (by omega) =
      intervalFace (n+1) (a+1) b (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change Fin (b+1) at j
  apply Fin.ext
  change a + ((0 : Fin (b+2)).succAbove (j : Fin (b+1))).val = a+1+j.val
  rw [skip_val, ite_eq_right (show ¬ j.val < (0 : Fin (b+2)).val from Nat.not_lt_zero _)]
  omega

end KingWalterExperiment
