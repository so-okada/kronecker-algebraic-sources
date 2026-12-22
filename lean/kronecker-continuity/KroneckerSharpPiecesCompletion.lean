import KroneckerFullActualUpper

/-! Complete periodic pieces using at most q-1 inserted runs per phase change. -/
set_option autoImplicit false
namespace KroneckerSharpPiecesCompletion
open KroneckerPeriodicWords KroneckerPhasePieces

def segment (W : List ℕ) (s n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => W.getD ((s+i.val) % W.length) 0)

@[simp] theorem segment_length (W : List ℕ) (s n : ℕ) :
    (segment W s n).length = n := by simp [segment]

theorem segment_append (W : List ℕ) (s n l : ℕ) :
    segment W s (n+l) = segment W s n ++ segment W (s+n) l := by
  simp only [segment, List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Fin.val_natAdd, Nat.add_assoc]

theorem segment_mod (W : List ℕ) (s t n : ℕ) (h : s % W.length = t % W.length) :
    segment W s n = segment W t n := by
  unfold segment
  congr 1
  funext i
  rw [Nat.add_mod s, Nat.add_mod t, h]

theorem segment_period (W : List ℕ) (s : ℕ) :
    segment W s W.length = W.rotate s := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [segment, List.getElem_ofFn, List.getElem_rotate]
    have hpos : 0 < W.length := by simpa using Nat.zero_lt_of_lt hi
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.mod_lt _ hpos), Option.getD_some, Nat.add_comm]

theorem segment_repeat (W : List ℕ) (s t : ℕ) :
    segment W s (t*W.length) = repeatRuns (W.rotate s) t := by
  induction t with
  | zero => simp [segment, repeatRuns]
  | succ t ih =>
    rw [Nat.succ_mul, segment_append, ih]
    rw [segment_mod W (s+t*W.length) s W.length (by simp)]
    rw [segment_period]
    rfl

theorem segment_take (W : List ℕ) (s r : ℕ) (hr : r ≤ W.length) :
    segment W s r = (W.rotate s).take r := by
  have h := segment_append W s r (W.length-r)
  rw [Nat.add_sub_of_le hr, segment_period] at h
  have ht := congrArg (List.take r) h
  have he : (segment W s r).take r = segment W s r :=
    List.take_of_length_le (by simp)
  simpa only [List.take_append, segment_length, Nat.sub_self, List.take_zero,
    List.append_nil, he] using ht.symm

theorem phase_piece_segment (W X : List ℕ) (hq : 0 < W.length) (h : PhasePiece W X) :
    ∃ j < W.length, X = segment W j X.length := by
  obtain ⟨j,n,r,hj,hr,rfl⟩ := h
  refine ⟨j % W.length, Nat.mod_lt _ hq, ?_⟩
  rw [phase_piece_length W j n r hr]
  rw [←segment_mod W j (j % W.length) _ (by simp)]
  rw [segment_append, segment_repeat,
    segment_mod W (j+n*W.length) j r (by simp), segment_take W j r hr.le]

theorem align_phase (s j q : ℕ) (hq : 0 < q) (hj : j < q) :
    ∃ p < q, (s+p) % q = j := by
  have hr := Nat.mod_lt s hq
  by_cases h : s % q ≤ j
  · have hp : j-s%q < q := by omega
    refine ⟨j-s%q, hp, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp, show s%q+(j-s%q)=j by omega,
      Nat.mod_eq_of_lt hj]
  · have hp : q+j-s%q < q := by omega
    refine ⟨q+j-s%q, hp, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp, show s%q+(q+j-s%q)=q+j by omega]
    simpa using Nat.mod_eq_of_lt hj

theorem pieces_segment (W : List ℕ) (hq : 0 < W.length) (pieces : List (List ℕ))
    (h : ∀ X ∈ pieces, PhasePiece W X) (s : ℕ) :
    ∃ K ≤ (W.length-1)*pieces.length,
      pieces.flatten.Sublist (segment W s (pieces.flatten.length+K)) := by
  induction pieces generalizing s with
  | nil => exact ⟨0,by simp,by simp [segment]⟩
  | cons X pieces ih =>
    obtain ⟨j,hj,hX⟩ := phase_piece_segment W X hq (h X (by simp))
    obtain ⟨p,hp,hphase⟩ := align_phase s j W.length hq hj
    obtain ⟨K,hK,hs⟩ := ih (fun Y hY => h Y (by simp [hY])) (s+p+X.length)
    refine ⟨p+K,?_,?_⟩
    · simp only [List.length_cons]
      have hp' : p ≤ W.length-1 := by omega
      nlinarith
    · have hx : segment W (s+p) X.length = X := by
        rw [segment_mod W (s+p) j X.length (hphase.trans (Nat.mod_eq_of_lt hj).symm)]
        exact hX.symm
      have hh := (List.sublist_append_right (segment W s p) X).append hs
      have hn : (X::pieces).flatten.length+(p+K) =
          p+(X.length+(pieces.flatten.length+K)) := by simp; omega
      rw [hn, segment_append, segment_append, hx]
      simpa only [List.flatten_cons, List.append_assoc, Nat.add_assoc] using hh

theorem pieces_completion (W : List ℕ) (hq : 0 < W.length) (pieces : List (List ℕ))
    (h : ∀ X ∈ pieces, PhasePiece W X) :
    ∃ t K, t*W.length = pieces.flatten.length+K ∧
      K ≤ (W.length-1)*(pieces.length+1) ∧
      pieces.flatten.Sublist (repeatRuns W t) := by
  obtain ⟨K,hK,hs⟩ := pieces_segment W hq pieces h 0
  obtain ⟨p,hp,hphase⟩ := align_phase (pieces.flatten.length+K) 0 W.length hq hq
  let N := pieces.flatten.length+K+p
  have hmod : N % W.length = 0 := hphase
  have hn : N / W.length * W.length = N := by
    have hh := Nat.mod_add_div N W.length
    rw [hmod] at hh
    simpa only [Nat.zero_add, Nat.mul_comm] using hh
  refine ⟨N/W.length,K+p,?_,?_,?_⟩
  · rw [hn]; dsimp [N]; omega
  · have hp' : p ≤ W.length-1 := by omega
    nlinarith
  · have he : segment W 0 N = repeatRuns W (N/W.length) := by
      conv_lhs => rw [←hn]
      simpa only [List.rotate_zero] using segment_repeat W 0 (N/W.length)
    rw [←he]
    have ht := List.sublist_append_left (segment W 0 (pieces.flatten.length+K))
      (segment W (0+(pieces.flatten.length+K)) p)
    rw [←segment_append] at ht
    exact hs.trans ht

end KroneckerSharpPiecesCompletion
