import KroneckerBLMMRSupport
import Mathlib

/-!
# The total compatible count under reversal and exchange of the axes

Work directly with the two inclusive source intervals. Reflection takes
the first witness to the second witness and exchanges the two strict
endpoint exclusions. A wrapped interval uses the second copy of the path.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive
open KroneckerStack KroneckerCompatibility KroneckerWeights KroneckerDyck
open KroneckerSourceCompatibility KroneckerSourceIntervalCounts
open KroneckerSourceGradingDictionary KroneckerSourcePartitions
open scoped BigOperators

def compatibleGrades {m N : ℕ} (shape : ℕ → Bool) (p q : ℕ) (d : Grades m N) : Prop :=
  Cyclic (rawTrace shape d) N ∧ hTotal shape (fun i => (d i).val) = q ∧
    vTotal shape (fun i => (d i).val) = p

def totalCount (m r s p q : ℕ) : ℕ :=
  weightedCount (compatibleGrades (m := m) (N := r+s) (pathShape r s) p q)

namespace Transpose

private def dual : Edge → Edge
  | .H g => .V g
  | .V g => .H g

private theorem dual_dual (e : Edge) : dual (dual e) = e := by cases e <;> rfl

variable {E F : ℕ → Edge} {N k : ℕ}

/-- The inclusive intervals [a,b] and [x,y] are paired by i ↦ k-i. -/
private theorem interval {a b x y : ℕ} (hay : a + y = k) (hbx : b + x = k)
    (hr : ∀ i j, i + j = k → E i = dual (F j))
    (f g : Edge → ℤ) (hfg : ∀ e, f (dual e) = g e) :
    (∑ i ∈ Finset.Ico a (b+1), f (E i)) = ∑ j ∈ Finset.Ico x (y+1), g (F j) := by
  refine Finset.sum_bij (fun i _ => k-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi ⊢
    omega
  · intro i hi j hj he
    rw [Finset.mem_Ico] at hi hj
    change k-i = k-j at he
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    refine ⟨k-j, Finset.mem_Ico.mpr (by omega), ?_⟩
    omega
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [hr i (k-i) (by omega), hfg]

private theorem witness {a b x y : ℕ} (hay : a + y = k) (hbx : b + x = k)
    (hr : ∀ i j, i + j = k → E i = dual (F j))
    (h : SourceH E a b ∨ SourceV E a b) : SourceH F x y ∨ SourceV F x y := by
  rcases h with ⟨e, ha, hb, ⟨g, hg⟩, he⟩ | ⟨e, ha, hb, ⟨g, hg⟩, he⟩
  · have hk : e + (k-e) = k := by omega
    refine Or.inr ⟨k-e, by omega, by omega, ⟨g, ?_⟩, ?_⟩
    · rw [← dual_dual (F (k-e)), ← hr e (k-e) hk, hg]; rfl
    · unfold HEquality KroneckerSourceIntervalCounts.vCount hWeight at he
      unfold VEquality KroneckerSourceIntervalCounts.hCount vWeight
      rw [interval hay hk hr vFlag hFlag (by intro z; cases z <;> rfl),
          interval hay hk hr hGrade vGrade (by intro z; cases z <;> rfl)] at he
      exact he
  · have hk : e + (k-e) = k := by omega
    refine Or.inl ⟨k-e, by omega, by omega, ⟨g, ?_⟩, ?_⟩
    · rw [← dual_dual (F (k-e)), ← hr e (k-e) hk, hg]; rfl
    · unfold VEquality KroneckerSourceIntervalCounts.hCount vWeight at he
      unfold HEquality KroneckerSourceIntervalCounts.vCount hWeight
      rw [interval hk hbx hr hFlag vFlag (by intro z; cases z <;> rfl),
          interval hk hbx hr vGrade hGrade (by intro z; cases z <;> rfl)] at he
      exact he

/-- A lifted source interval has length at most one period. Its reflection
uses the antidiagonal of size N or 2N according to whether it wraps. -/
private theorem cyclic (hp : ∀ i, E (i+N) = E i) (hp' : ∀ i, F (i+N) = F i)
    (hr : ∀ i j, i+j+1=N → E i = dual (F j)) (h : Cyclic E N) : Cyclic F N := by
  intro u v hu hv huF hvF
  let a := N-1-v
  let b := N-1-u
  have ha : a < N := by dsimp [a]; omega
  have hb : b < N := by dsimp [b]; omega
  have hav : a+v+1=N := by dsimp [a]; omega
  have hbu : b+u+1=N := by dsimp [b]; omega
  have haE : PositiveH E a := by
    obtain ⟨g,hg,he⟩ := hvF
    exact ⟨g,hg,by rw [hr a v hav, he]; rfl⟩
  have hbE : PositiveV E b := by
    obtain ⟨g,hg,he⟩ := huF
    exact ⟨g,hg,by rw [hr b u hbu, he]; rfl⟩
  have hw := h a b ha hb haE hbE
  have hk : a + lift N u v = lift N a b + u := by
    unfold lift
    split_ifs <;> omega
  refine witness (E := E) (F := F) (a := a) (b := lift N a b)
    (x := u) (y := lift N u v) hk rfl ?_ hw
  intro i j hij
  have hd : i+j+1=N ∨ i+j+1=N+N := by
    unfold lift at hij
    split_ifs at hij <;> omega
  rcases hd with h1 | h2
  · exact hr i j h1
  by_cases hi : N ≤ i
  · calc
      E i = E (i-N) := by simpa only [Nat.sub_add_cancel hi] using hp (i-N)
      _ = dual (F j) := hr (i-N) j (by omega)
  · have hj : N ≤ j := by omega
    calc
      E i = dual (F (j-N)) := hr i (j-N) (by omega)
      _ = dual (F j) := by rw [← hp' (j-N), Nat.sub_add_cancel hj]

private def rev (N : ℕ) : Fin N ≃ Fin N where
  toFun i := ⟨N-1-i.val, by omega⟩
  invFun i := ⟨N-1-i.val, by omega⟩
  left_inv i := by
    apply Fin.ext
    change N-1-(N-1-i.val) = i.val
    omega
  right_inv i := by
    apply Fin.ext
    change N-1-(N-1-i.val) = i.val
    omega

private theorem rev_val (i : Fin N) : (rev N i).val = N-1-i.val := rfl

private theorem rev_rev (i : Fin N) : rev N (rev N i) = i := by
  apply Fin.ext
  rw [rev_val, rev_val]
  omega

private def revGrades (m N : ℕ) : Grades m N ≃ Grades m N where
  toFun d i := d (rev N i)
  invFun d i := d (rev N i)
  left_inv d := by funext i; exact congrArg d (rev_rev i)
  right_inv d := by funext i; exact congrArg d (rev_rev i)

private theorem rev_grades_eq {m : ℕ} (d : Grades m N) (i : Fin N) :
    revGrades m N d (rev N i) = d i := congrArg d (rev_rev i)

private theorem rev_weight {m : ℕ} (d : Grades m N) :
    weight (revGrades m N d) = weight d :=
  Equiv.prod_comp (rev N) (fun i => Nat.choose m (d i).val)

private theorem compat_iff {m : ℕ} {φ ψ : ℕ → Bool}
    (ht : ∀ i j : ℕ, i+j+1=N → ψ j = !(φ i))
    (p q : ℕ) (d : Grades m N) :
    compatibleGrades φ p q d ↔ compatibleGrades ψ q p (revGrades m N d) := by
  let d' := revGrades m N d
  have hr : ∀ i j : ℕ, i+j+1=N → rawTrace φ d i = dual (rawTrace ψ d' j) := by
    intro i j hij
    have hi : i < N := by omega
    have hj : j < N := by omega
    have he : (⟨j,hj⟩ : Fin N) = rev N ⟨i,hi⟩ := by
      apply Fin.ext
      rw [rev_val]
      change j = N-1-i
      omega
    have hg : d' ⟨j,hj⟩ = d ⟨i,hi⟩ := by rw [he]; exact rev_grades_eq d _
    rw [raw_before φ d i hi, raw_before ψ d' j hj, ht i j hij, hg]
    cases φ i <;> rfl
  have hs : ∀ i j : ℕ, i+j+1=N → rawTrace ψ d' i = dual (rawTrace φ d j) := by
    intro i j hij
    rw [hr j i (by omega), dual_dual]
  have per (f : ℕ → Bool) (g : Grades m N) (i : ℕ) :
      rawTrace f g (i+N) = rawTrace f g i := by
    rw [raw_eq_representative]
    exact trace_periodic _ _ _
  have hc : Cyclic (rawTrace φ d) N ↔ Cyclic (rawTrace ψ d') N :=
    ⟨cyclic (per φ d) (per ψ d') hr, cyclic (per ψ d') (per φ d) hs⟩
  have hshape (i : Fin N) : ψ (rev N i).val = !(φ i.val) := by
    apply ht
    rw [rev_val]
    omega
  have hh : hTotal φ (fun i => (d i).val) = vTotal ψ (fun i => (d' i).val) := by
    unfold hTotal vTotal
    refine Fintype.sum_equiv (rev N) _ _ ?_
    intro i
    simp only [hTerm, vTerm, hshape, d', rev_grades_eq]
    cases φ i.val <;> rfl
  have hv : vTotal φ (fun i => (d i).val) = hTotal ψ (fun i => (d' i).val) := by
    unfold hTotal vTotal
    refine Fintype.sum_equiv (rev N) _ _ ?_
    intro i
    simp only [hTerm, vTerm, hshape, d', rev_grades_eq]
    cases φ i.val <;> rfl
  unfold compatibleGrades
  rw [hc, hh, hv]
  exact and_congr Iff.rfl and_comm

private theorem count_eq {φ ψ : ℕ → Bool} (ht : ∀ i j : ℕ, i+j+1=N → ψ j = !(φ i))
    (m p q : ℕ) :
    weightedCount (compatibleGrades (m := m) (N := N) φ p q) =
      weightedCount (compatibleGrades (m := m) (N := N) ψ q p) := by
  classical
  unfold weightedCount
  refine Fintype.sum_equiv (revGrades m N) _ _ ?_
  intro d
  simp only [compat_iff ht p q d, rev_weight]

/-- The rank before a reversed edge is the rank just after the original
edge. The two integer moduli are the same even for nonprimitive shapes. -/
private theorem shape_eq {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (i j : ℕ) (hij : i+j+1=r+s) : pathShape s r j = !(pathShape r s i) := by
  have ht : j*r + s*(r+s) = (i+1)*s + j*(r+s) := by
    calc
      j*r + s*(r+s) = j*r + s*(i+j+1) := by rw [hij]
      _ = (i+1)*s + j*(r+s) := by ring
  have he : coord s r j = coord r s (i+1) := by
    unfold coord
    rw [Nat.add_comm s r]
    simpa only [Nat.add_mul_mod_self_right] using congrArg (fun n : ℕ => n % (r+s)) ht
  have hb := coord_bound (by omega : 0 < r+s) i
  unfold pathShape
  rw [he, coord_step hr hs]
  by_cases h : coord r s i < r
  · rw [ite_eq_left h, decide_eq_true h, decide_eq_false (by omega : ¬ coord r s i + s < s)]; rfl
  · rw [ite_eq_right h, decide_eq_false h, decide_eq_true (by omega : coord r s i-r < s)]; rfl

end Transpose

theorem totalCount_swap (m r s p q : ℕ) (hr : 0 < r) (hs : 0 < s) :
    totalCount m r s p q = totalCount m s r q p := by
  unfold totalCount
  rw [Nat.add_comm s r]
  exact Transpose.count_eq (Transpose.shape_eq hr hs) m p q

end BLMMRPrimitive
end
