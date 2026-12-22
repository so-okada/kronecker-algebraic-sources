import KroneckerBLMMRRootedGrading

/-! Transfer a located grading along its rooted window and extend by zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BLMMR410
open KroneckerStack KroneckerCompatibility KroneckerDyck KroneckerTight
open KroneckerSourceIntervalCounts KroneckerSourceHorizontalShadow
open KroneckerSourceNaturalGradings KroneckerSourceGradingDictionary
open KroneckerDirectShadowBudget KroneckerSourcePeriodicSums
open KroneckerSourcePartitions KroneckerSourcePartitionSums
variable {r : Ray}

theorem transfer_root {E F : ℕ → Edge} {n : ℕ} (he : ∀ i, i < n → E i = F i)
    (h : RootComponent E n) : RootComponent F n := by
  have hd (k : ℕ) (hk : k ≤ n) : debt E k = debt F k := by
    unfold debt
    rw [walk_sum,walk_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i ((Finset.mem_range.mp hi).trans_le hk)]
  refine ⟨h.1,?_,(hd n le_rfl).symm.trans h.2.2.1,?_⟩
  · simpa only [PositiveH,he 0 h.1] using h.2.1
  · intro k hk hk'
    rw [← hd k hk'.le]
    exact h.2.2.2 k hk hk'

theorem transfer_linear {E F : ℕ → Edge} {n : ℕ} (he : ∀ i, i < n → E i = F i)
    (h : LinearCompatible E n) : LinearCompatible F n := by
  intro u v huv hv hu' hv'
  have h₁ : PositiveH E u := by simpa only [PositiveH,he u (huv.trans hv)] using hu'
  have h₂ : PositiveV E v := by simpa only [PositiveV,he v hv] using hv'
  have hw := witness_interval_congr (E:=E) (F:=F) (p:=u) (q:=u) (l:=v-u)
    (fun k hk => he (u+k) (by omega))
  rw [Nat.add_sub_of_le huv.le] at hw
  exact hw.mp (h u v huv hv h₁ h₂)

namespace Frame
variable (D B : Frame r)

def copy (g : Fin D.n → ℕ) (s : Fin r.g) (i : Fin B.n) : ℕ :=
  let j := (offset s + i.val) % B.n
  if j < r.size then (D.word g s j).grade else 0

theorem read (g : Fin D.n → ℕ) (s : Fin r.g) (i : ℕ) :
    (D.word g s i).grade =
      g ⟨(D.start s+i)%D.n,Nat.mod_lt _ D.positive⟩ := by
  simp only [word,shift,edges,naturalTrace,dite_eq_right D.positive.ne']
  split <;> rfl

theorem copy_grade (g : Fin D.n → ℕ) (s : Fin r.g) (i : ℕ) (hi : i < B.n) :
    (B.word (D.copy B g s) s i).grade = if i < r.size then (D.word g s i).grade else 0 := by
  rw [B.read]
  have he : offset s + (B.start s+i) = i+B.n := by have := B.start_add s; omega
  simp only [copy,Nat.add_mod_mod,he,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem copy_edges (g : Fin D.n → ℕ) (s : Fin r.g) (i : ℕ) (hi : i < r.size) :
    D.word g s i = B.word (D.copy B g s) s i := by
  have h := D.copy_grade B g s i (hi.trans_le (show r.size ≤ B.n from B.large))
  rw [ite_eq_left hi] at h
  unfold word shift at h ⊢
  exact (D.direction g (D.start s+i)).trans (by
    conv_rhs => rw [B.direction (D.copy B g s) (B.start s+i)]
    simp only [h,D.same_window B s i hi])

theorem copy_located {g : Fin D.n → ℕ} {s : Fin r.g} (hl : D.Located g s) :
    B.Located (D.copy B g s) s := by
  refine ⟨transfer_root (D.copy_edges B g s) hl.1,?_⟩
  intro i hi hi'
  rw [D.copy_grade B g s i hi',ite_eq_right (not_lt.mpr hi)]

theorem copy_back {g : Fin D.n → ℕ} {s : Fin r.g} (hl : D.Located g s) :
    B.copy D (D.copy B g s) s = g := by
  funext i
  let j := (offset s + i.val) % D.n
  have hj : j < D.n := Nat.mod_lt _ D.positive
  have hid : (D.start s+j)%D.n = i.val := by
    unfold j
    rw [Nat.add_mod_mod,← Nat.add_assoc,D.start_add,Nat.add_comm,Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
  have h : (D.word g s j).grade = g i := by
    rw [D.read]
    exact congrArg g (Fin.ext hid)
  change (if j < r.size then (B.word (D.copy B g s) s j).grade else 0) = g i
  split
  next hi => rw [← D.copy_edges B g s j hi,h]
  next hi => exact (hl.2 j (by omega) hj).symm.trans h

theorem sum_window {g : Fin D.n → ℕ} {s : Fin r.g} (hl : D.Located g s)
    (f : Edge → ℤ) (hz : ∀ e : Edge, e.grade = 0 → f e = 0) :
    (∑ j ∈ Finset.Ico 0 D.n, f (D.edges g j)) =
      ∑ j ∈ Finset.Ico 0 r.size, f (D.word g s j) := by
  rw [← shift_sum (D.periodic g) (D.start s) f]
  change (∑ j ∈ Finset.Ico 0 D.n, f (D.word g s j)) = _
  rw [← interval_add f (D.word g s) 0 r.size D.n (Nat.zero_le _) D.large]
  have he : (∑ j ∈ Finset.Ico r.size D.n, f (D.word g s j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h := Finset.mem_Ico.mp hj
    exact hz _ (hl.2 j h.1 h.2)
  rw [he,add_zero]

theorem copy_sum {g : Fin D.n → ℕ} {s : Fin r.g} (hl : D.Located g s)
    (f : Edge → ℤ) (hz : ∀ e : Edge, e.grade = 0 → f e = 0) :
    (∑ j ∈ Finset.Ico 0 B.n, f (B.edges (D.copy B g s) j)) =
      ∑ j ∈ Finset.Ico 0 D.n, f (D.edges g j) := by
  rw [B.sum_window (D.copy_located B hl) f hz,D.sum_window hl f hz]
  apply Finset.sum_congr rfl
  intro i hi
  rw [D.copy_edges B g s i (Finset.mem_Ico.mp hi).2]

theorem copy_tight {g : Fin D.n → ℕ} {s : Fin r.g} (hl : D.Located g s)
    (ht : NaturalTight D.shape r.a r.b g) :
    NaturalTight B.shape r.a r.b (D.copy B g s) := by
  let g' := D.copy B g s
  have hl' : B.Located g' s := D.copy_located B hl
  have hp := B.periodic g'
  refine ⟨(KroneckerSourceCompatibility.cyclic_iff hp).mpr ?_,?_,?_,
    (support_iff_internal _ _).mpr ?_⟩
  · have hc := (shift_cyclic (D.periodic g) D.positive (D.start s)).mpr
      ((KroneckerSourceCompatibility.cyclic_iff (D.periodic g)).mp ht.1)
    have hlin := (cyclic_iff_linear hl.1).mp
      ((KroneckerComponent.zero_extension_compatible hl.1 D.large hl.2).mp hc)
    apply (shift_cyclic hp B.positive (B.start s)).mp
    apply (KroneckerComponent.zero_extension_compatible hl'.1 B.large hl'.2).mpr
    exact (cyclic_iff_linear hl'.1).mpr (transfer_linear (D.copy_edges B g s) hlin)
  · exact (D.copy_sum B hl hGrade
      (fun e h => ((KroneckerSourceDominantShadow.zero_grade_iff e).mp h).1)).trans ht.2.1
  · exact (D.copy_sum B hl vGrade
      (fun e h => ((KroneckerSourceDominantShadow.zero_grade_iff e).mp h).2)).trans ht.2.2.1
  · have h := support_shift (shift_periodic hp (B.start s)) ((offset_lt s).trans B.large)
      (root_shadow_support hl'.1 hl'.2)
    have he : (fun k => shift (B.edges g') (B.start s) (offset s+k)) = B.edges g' := by
      funext k
      unfold shift
      rw [← Nat.add_assoc,B.start_add,Nat.add_comm,hp]
    rw [he] at h
    exact h

end Frame
end BLMMR410
