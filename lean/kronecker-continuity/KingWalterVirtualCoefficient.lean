import KingWalterDiagonalExtension

/-! Coefficients of a normalized quotient of characteristic series.
The recursion and pullback computation need only bilinearity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace KingWalterExperiment
open CategoryTheory

variable {X Y : TopCat.{0}}

def virtualCoefficient (m : DualProduct X) (source target : ℕ → TotalDual X) :
    ℕ → TotalDual X
  | n => target n - ∑ i : Fin n, m (virtualCoefficient m source target i.val) (source (n-i.val))
termination_by n => n
decreasing_by exact i.isLt

theorem virtualCoefficient_spec (m : DualProduct X) (source target : ℕ → TotalDual X)
    (one : TotalDual X) (hunit : ∀ a, m a one = a) (h0 : source 0 = one) (n : ℕ) :
    (∑ i : Fin (n+1), m (virtualCoefficient m source target i.val) (source (n-i.val))) = target n := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self,h0,hunit]
  conv => lhs; rhs; rw [virtualCoefficient]
  rw [add_comm,sub_add_cancel]

theorem virtualCoefficient_unique (m : DualProduct X) (source target c : ℕ → TotalDual X)
    (one : TotalDual X) (hunit : ∀ a, m a one = a) (h0 : source 0 = one)
    (hc : ∀ n, (∑ i : Fin (n+1), m (c i.val) (source (n-i.val))) = target n) :
    c = virtualCoefficient m source target := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := hc n
    rw [Fin.sum_univ_castSucc] at he
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self,h0,hunit] at he
    rw [virtualCoefficient]
    have hs : (∑ i : Fin n, m (c i.val) (source (n-i.val))) =
        ∑ i : Fin n, m (virtualCoefficient m source target i.val) (source (n-i.val)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt]
    change c n = target n - ∑ i : Fin n,
      m (virtualCoefficient m source target i.val) (source (n-i.val))
    rw [← he,hs,add_comm,add_sub_cancel_right]

theorem virtualCoefficient_pull (g : X ⟶ Y) (m : DualProduct X) (v : DualProduct Y)
    (hp : ∀ a b, pullDual g (v a b) = m (pullDual g a) (pullDual g b))
    (s t : ℕ → TotalDual X) (S T : ℕ → TotalDual Y)
    (hs : ∀ i, pullDual g (S i) = s i) (ht : ∀ i, pullDual g (T i) = t i) (n : ℕ) :
    pullDual g (virtualCoefficient v S T n) = virtualCoefficient m s t n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : virtualCoefficient v S T n = T n -
        ∑ i : Fin n, v (virtualCoefficient v S T i.val) (S (n-i.val)) := by
      rw [virtualCoefficient]
    rw [he]
    conv => rhs; rw [virtualCoefficient]
    rw [map_sub, map_sum, ht]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hp,ih i.val i.isLt,hs]

end KingWalterExperiment
