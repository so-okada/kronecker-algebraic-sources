import MonicSections
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import Mathlib.FieldTheory.IsRealClosed.Real

/-! Section 2.1. Derive monotonicity and uniqueness of a root with prescribed
weak derivative signs from the Rolle theorem in TauCeti.FieldTheory.RealClosure.AbstractRolle. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Polynomial

/-- Weak signs survive specialization at a boundary, even if one or
both values become zero. -/
def sameWeakSign (s t : ℝ) : Prop := (0 ≤ s ∧ 0 ≤ t) ∨ (s ≤ 0 ∧ t ≤ 0)

/-- Descend the derivative chain. On a closed interval where all the
derivatives have compatible endpoint signs, the polynomial is monotone
in one of the two directions. -/
theorem monotone_of_weak_thom (p : Polynomial ℝ) {a b : ℝ}
    (h : ∀ i : ℕ, sameWeakSign (((derivative^[i]) p).eval a) (((derivative^[i]) p).eval b)) :
    MonotoneOn p.eval (Icc a b) ∨ AntitoneOn p.eval (Icc a b) := by
  have aux (n : ℕ) (q : Polynomial ℝ) (hn : derivative^[n] q = 0)
      (hs : ∀ i : ℕ, sameWeakSign (((derivative^[i]) q).eval a) (((derivative^[i]) q).eval b)) :
      MonotoneOn q.eval (Icc a b) ∨ AntitoneOn q.eval (Icc a b) := by
    induction n generalizing q with
    | zero =>
      have hq : q = 0 := hn
      subst q
      exact Or.inl fun _ _ _ _ _ => by simp
    | succ n ih =>
      have hd : derivative^[n] q.derivative = 0 := by
        simpa only [Function.iterate_succ_apply] using hn
      have hd' (i : ℕ) : sameWeakSign (((derivative^[i]) q.derivative).eval a)
          (((derivative^[i]) q.derivative).eval b) := by
        simpa only [Function.iterate_succ_apply] using hs (i + 1)
      rcases hd' 0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        apply q.monotoneOn_of_derivative_nonneg
        intro y hy
        have hab := hy.1.trans hy.2
        rcases ih _ hd hd' with hm | hm
        · exact le_trans ha (hm ⟨le_rfl, hab.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le)
        · exact le_trans hb (hm ⟨hy.1.le, hy.2.le⟩ ⟨hab.le, le_rfl⟩ hy.2.le)
      · right
        apply q.antitoneOn_of_derivative_nonpos
        intro y hy
        have hab := hy.1.trans hy.2
        rcases ih _ hd hd' with hm | hm
        · exact le_trans (hm ⟨hy.1.le, hy.2.le⟩ ⟨hab.le, le_rfl⟩ hy.2.le) hb
        · exact le_trans (hm ⟨le_rfl, hab.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le) ha
  exact aux (p.natDegree + 1) p (iterate_derivative_eq_zero (by omega)) h

/-- A nonzero polynomial cannot have two distinct roots in the same
closed Thom sign condition. -/
theorem weak_thom_unique (p : Polynomial ℝ) (hp : p ≠ 0) {a b : ℝ}
    (ha : p.eval a = 0) (hb : p.eval b = 0)
    (h : ∀ i : ℕ, sameWeakSign ((derivative^[i] p).eval a) ((derivative^[i] p).eval b)) :
    a = b := by
  have no {u v : ℝ} (hu : p.eval u = 0) (hv : p.eval v = 0)
      (hs : ∀ i : ℕ, sameWeakSign ((derivative^[i] p).eval u) ((derivative^[i] p).eval v))
      (huv : u < v) : False := by
    apply Set.Ioo_infinite huv
    apply p.roots.toFinset.finite_toSet.subset
    intro t ht
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    change p.eval t = 0
    have hl : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
    have hr : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
    have hm : t ∈ Icc u v := ⟨ht.1.le, ht.2.le⟩
    rcases monotone_of_weak_thom p hs with H | H
    · exact le_antisymm ((H hm hr ht.2.le).trans_eq hv) (hu.symm.trans_le (H hl hm ht.1.le))
    · exact le_antisymm ((H hl hm ht.1.le).trans_eq hu) (hv.symm.trans_le (H hm hr ht.2.le))
  exact le_antisymm (le_of_not_gt (no hb ha (fun i => Or.imp (fun h => And.intro h.2 h.1) (fun h => And.intro h.2 h.1) (h i))))
    (le_of_not_gt (no ha hb h))

end KingDimcaExperiment

#print axioms KingDimcaExperiment.monotone_of_weak_thom
#print axioms KingDimcaExperiment.weak_thom_unique
