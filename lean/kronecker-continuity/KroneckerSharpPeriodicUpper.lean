import KroneckerFullActualUpper
import KroneckerManuscriptOuterExtension

/-! The periodic completion with the exact surplus and padding of Lemma 5.10. -/
set_option autoImplicit false
namespace KroneckerSharpPeriodicUpper
open KroneckerWordCounts KroneckerPeriodicWords KroneckerColoredShell
open KroneckerFullPaletteSublist KroneckerFullPaletteBufferCount
open KroneckerPeriodMarkerRaise KroneckerPeriodicCapIdentity
open KroneckerManuscriptOuterExtension KroneckerDrainingCollars

theorem exact_cap_count {m u v : ℕ} (hm : 3 ≤ m) (T X : List ℕ) (t : ℕ)
    (hW : ∀ r ∈ u::(T++[v]), 1 ≤ r ∧ r ≤ m-1) (hu : u+2 ≤ m)
    (hX : X.Sublist (repeatRuns (u::(T++[v])) t)) :
    runCount m (X++[1]) 0 ≤
      runCount m (repeatRuns (u::(T++[v])) (t+2+2*(u-1)))
        (t*(u::(T++[v])).length-X.length) := by
  let W := u::(T++[v])
  obtain ⟨f,hf⟩ := balanced_injection m hm W (T++[v]) (runWord (X++[1])) 0
    (by simp [W]) (by simp [W]; omega) hW
    (fun r hr => hW r (by simp [hr]))
  have houter := Nat.card_le_card_of_injective f hf
  change pathCount m (runWord (X++[1])) 0 ≤
    pathCount m (runWord W ++ runWord (X++[1]) ++ runWord (T++[v])) 0 at houter
  obtain ⟨p⟩ := sublist_complete (m:=m) hX
    (fun r hr => (hW r (mem_repeatRuns W t hr)).2.trans (by omega))
    (T++[v]) (1::T)
  have hmiddle := buffered_program_count p u v 0
  simp only [shellPath_runWord, Nat.zero_add, repeatRuns_length] at hmiddle
  have hstart : runCount m (X++[1]) 0 ≤
      runCount m (u::((T++[v])++repeatRuns W t++[1]++T)++[v])
        (t*W.length-X.length) := by
    apply le_trans (b := runCount m (u::((T++[v])++X++[1]++T)++[v]) 0)
    · simpa only [runCount, W, runWord, List.cons_append, List.singleton_append,
        List.append_assoc, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil] using houter
    · simpa only [runCount, W, List.cons_append, List.singleton_append, List.append_assoc,
        List.nil_append] using hmiddle
  have hraise := period_marker_raise hm T hW hu
    (u::((T++[v])++repeatRuns W t)) (T++[v]) (t*W.length-X.length)
  have hraise' : runCount m (u::((T++[v])++repeatRuns W t++[1]++T)++[v])
      (t*W.length-X.length) ≤
      runCount m (repeatRuns W (u-1)++
        (u::((T++[v])++repeatRuns W t++[u]++T)++[v])++repeatRuns W (u-1))
        (t*W.length-X.length) := by
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using hraise
  rw [cap_identity] at hraise'
  exact hstart.trans hraise'

theorem exact_split_upper {m u v : ℕ} (hm : 3 ≤ m) (T X : List ℕ) (t H : ℕ)
    (hW : ∀ r ∈ u::(T++[v]), 1 ≤ r ∧ r ≤ m-1) (hu : u+2 ≤ m)
    (hX : X.Sublist (repeatRuns (u::(T++[v])) t))
    (hH : t*(u::(T++[v])).length-X.length ≤ (u::(T++[v])).length*H) :
    runCount m (X++[1]) 0 ≤ periodicCount m (u::(T++[v])) (t+2*u+2*H) := by
  let W := u::(T++[v])
  have hrep : ∀ r ∈ repeatRuns W H, 1 ≤ r ∧ r ≤ m-1 :=
    fun r hr => hW r (mem_repeatRuns W H hr)
  have hcap := exact_cap_count hm T X t hW hu hX
  have hfinal := zero_surplus_collars m hm (repeatRuns W H) (repeatRuns W H)
    (repeatRuns W (t+2+2*(u-1))) (t*W.length-X.length) rfl
    (by simpa only [repeatRuns_length, Nat.mul_comm] using hH) hrep hrep
  rw [←repeatRuns_add, ←repeatRuns_add] at hfinal
  have hu0 := (hW u (by simp)).1
  have he : H + (t+2+2*(u-1)) + H = t+2*u+2*H := by omega
  rw [he] at hfinal
  exact hcap.trans hfinal

end KroneckerSharpPeriodicUpper
