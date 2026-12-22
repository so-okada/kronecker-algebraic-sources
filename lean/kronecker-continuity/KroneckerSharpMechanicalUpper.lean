import KroneckerSharpPiecesCompletion
import KroneckerSharpPeriodicUpper

/-! Mechanical upper comparison with the finite constants of Lemma 5.10. -/
set_option autoImplicit false
namespace KroneckerSharpMechanicalUpper
open KroneckerPeriodicWords KroneckerWordCounts KroneckerMechanicalWords
open KroneckerMechanicalRuns KroneckerRationalWordRotation KroneckerRationalHeadBound
open KroneckerGoodIntervals KroneckerGoodIntervalPhasePiece KroneckerGoodPartitionUpper
open KroneckerSparseGoodPartition KroneckerIntervalBadStarts KroneckerBadWindowBounds
open KroneckerRationalPeriodAlphabet KroneckerPeriodEndpoints

theorem exact_periodic_upper {m : ℕ} (hm : 3 ≤ m) (W X : List ℕ) (t H k : ℕ)
    (hq : 2 ≤ W.length) (hhead : ∃ V, W = k::V) (hk : k+2 ≤ m)
    (hW : ∀ r ∈ W, 1 ≤ r ∧ r ≤ m-1)
    (hX : X.Sublist (repeatRuns W t)) (hH : t*W.length-X.length ≤ W.length*H) :
    runCount m (X++[1]) 0 ≤ periodicCount m W (t+2*k+2*H) := by
  obtain ⟨V,rfl⟩ := hhead
  obtain ⟨u,v,T,he⟩ := period_endpoints (k::V) hq
  have hu : u=k := (List.cons.inj he).1.symm
  subst u
  rw [he] at hW hX hH ⊢
  exact KroneckerSharpPeriodicUpper.exact_split_upper hm T X t H hW hk hX hH

theorem rational_head (p q : ℕ) (hq : 0 < q) :
    ∃ V, rationalPeriod p q = ⌊(p : ℝ)/(q : ℝ)⌋₊ :: V := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  simp only [rationalPeriod, mechanicalWord, List.ofFn_succ, Nat.zero_add, Fin.val_zero]
  rw [initial_run_floor]
  exact ⟨_,rfl⟩

theorem exact_mechanical_upper {m : ℕ} (hm : 3 ≤ m) (p q : ℕ)
    (hq : 1 < q) (hc : p.Coprime q) (s u : ℝ) (n : ℕ)
    (hlo : 1 ≤ (p : ℝ)/(q : ℝ)) (hhi : (p : ℝ)/(q : ℝ) < (m-1 : ℕ))
    (hs : |s-(p : ℝ)/(q : ℝ)| < 1/(q : ℝ)^2) :
    ∃ K, K ≤ (q-1)*(badWindows s u (p : ℤ) q (n+1-q)+2) ∧ q ∣ n+K ∧
      runCount m (mechanicalWord s u 0 n++[1]) 0 ≤
        periodicCount m (rationalPeriod p q)
          ((n+K)/q+2*⌊(p : ℝ)/(q : ℝ)⌋₊+2*⌈(K : ℝ)/(q : ℝ)⌉₊) := by
  obtain ⟨parts,hparts,hcount⟩ := sparse_good_partition s u (p : ℤ) q 0 n hq
  let words := parts.map (fun z => mechanicalWord s u z.1 z.2)
  have hflat : words.flatten=mechanicalWord s u 0 n := by
    simpa only [words,List.flatMap] using hparts.1
  have hp : ∀ X ∈ words, KroneckerPhasePieces.PhasePiece (rationalPeriod p q) X := by
    intro X hX
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hX
    exact good_interval_phase_piece p q hq hc s u z.1 z.2 hs (hparts.2 z hz)
  obtain ⟨t,K,ht,hK,hsub⟩ := KroneckerSharpPiecesCompletion.pieces_completion
    (rationalPeriod p q) (by rw [rationalPeriod_length]; omega) words hp
  rw [rationalPeriod_length,hflat,mechanicalWord_length] at ht
  rw [rationalPeriod_length] at hK
  rw [hflat] at hsub
  rw [interval_bad_origin] at hcount
  have hK' : K ≤ (q-1)*(badWindows s u (p : ℤ) q (n+1-q)+2) := by
    simp only [words,List.length_map] at hK
    exact hK.trans (Nat.mul_le_mul_left (q-1) (by omega))
  refine ⟨K,hK',⟨t,by simpa only [Nat.mul_comm] using ht.symm⟩,?_⟩
  have htq : (n+K)/q=t := by rw [←ht]; exact Nat.mul_div_cancel t (by omega)
  rw [htq]
  apply exact_periodic_upper hm (rationalPeriod p q) (mechanicalWord s u 0 n) t
    ⌈(K : ℝ)/(q : ℝ)⌉₊ ⌊(p : ℝ)/(q : ℝ)⌋₊
  · rw [rationalPeriod_length]; omega
  · exact rational_head p q (by omega)
  · have hk := (Nat.floor_lt (show 0 ≤ (p : ℝ)/(q : ℝ) by positivity)).mpr hhi
    omega
  · exact rationalPeriod_legal p q (m-1) hlo hhi.le
  · exact hsub
  · rw [rationalPeriod_length,mechanicalWord_length,ht,Nat.add_sub_cancel_left]
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hceil := Nat.le_ceil ((K : ℝ)/(q : ℝ))
    have hmul := (div_le_iff₀ hqR).mp hceil
    exact_mod_cast (by simpa only [mul_comm] using hmul :
      (K : ℝ) ≤ (q : ℝ)*(⌈(K : ℝ)/(q : ℝ)⌉₊ : ℝ))

open KroneckerFiniteWindows KroneckerAppendedWindows
open KroneckerFrameSlope KroneckerFrameBadDensity

theorem bad_windows_le_append (X : List ℕ) (r : ℕ) (p : ℤ) (q : ℕ) :
    badWordWindows X p q ≤ badWordWindows (X++[r]) p q := by
  unfold badWordWindows
  rw [←old_bad_windows_preserved X r p q]
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  apply Finset.range_mono
  simp only [List.length_append, List.length_singleton]
  omega

theorem exact_frame_upper {m : ℕ} (hm : 3 ≤ m) (p q a b d : ℕ)
    (hq : 1 < q) (hc : p.Coprime q)
    (hlo : 1 ≤ (p : ℝ)/(q : ℝ)) (hhi : (p : ℝ)/(q : ℝ) < (m-1 : ℕ))
    (hs0 : 0 ≤ frameSlope a b d)
    (hs : |frameSlope a b d-(p : ℝ)/(q : ℝ)| < 1/(q : ℝ)^2) :
    ∃ K, K ≤ (q-1)*(badWordWindows (frameWord a b d) (p : ℤ) q+2) ∧ q ∣ a+K ∧
      runCount m (frameWord a b d) 0 ≤ periodicCount m (rationalPeriod p q)
        ((a+K)/q+2*⌊(p : ℝ)/(q : ℝ)⌋₊+2*⌈(K : ℝ)/(q : ℝ)⌉₊) := by
  obtain ⟨K,hK,hd,hcount⟩ := exact_mechanical_upper hm p q hq hc
    (frameSlope a b d) 0 a hlo hhi hs
  have hbad := bad_windows_le_append (mechanicalWord (frameSlope a b d) 0 0 a) 1 (p : ℤ) q
  rw [badWordWindows_mechanical _ _ _ _ _ hs0] at hbad
  exact ⟨K,hK.trans (Nat.mul_le_mul_left (q-1) (Nat.add_le_add_right hbad 2)),hd,hcount⟩

end KroneckerSharpMechanicalUpper
