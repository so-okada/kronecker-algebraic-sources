import KroneckerManuscriptGradingSets
import KroneckerColoredShell

/-!
# Shell paths and shell gradings

The graded-edge encoding uses the manuscript vertical length v; its internal suffix parameter
is v-1. KroneckerExplicitShellGrading defines the pointwise grading on the geometric shell
path.

PDF references:
- Definition 3.1 (`def:shell`, p. 38)
- Lemma 3.3 (`lem:shell`, p. 39)
-/
set_option autoImplicit false
namespace KroneckerManuscriptShell
open KroneckerStack

/-- Definition 3.1. Shell paths and gradings. -/
def Shell (xs : List (List Edge × ℕ)) (u v ε : ℕ) : List Edge :=
  shell u (v-1) ε xs

theorem Shell_eq (xs : List (List Edge × ℕ)) (u v ε : ℕ) :
    Shell xs u v ε = [.H (u+1)] ++ List.replicate u (.V 0) ++
      xs.flatMap Prod.fst ++ [.H (v-1)] ++ List.replicate (v-1) (.V 0) ++
        [.V (xs.length+1+ε)] := rfl

/-- Definition 3.4. In the graded-word encoding the length of xs is j
and its second coordinates are the prescribed surpluses. -/
def PathOutLenDrainSurp (m : ℕ) (xs : List (List Edge × ℕ)) (u v ε : ℕ) : Prop :=
  xs.length + 1 + ε ≤ m ∧ (1 ≤ u ∧ u ≤ m-1) ∧ (1 ≤ v ∧ v ≤ m-1) ∧
    ((xs.length ≤ 2 ∧ ε = 0) ∨ (xs.length = 1 ∧ ε = 1)) ∧
    ε ≤ (xs.map Prod.snd).sum

/-- Lemma 3.5. The drain condition includes the required positive surplus
when there is a single input and one unit is drained. -/
theorem recolor_input {m u v ε : ℕ} {xs : List (List Edge × ℕ)}
    (h : PathOutLenDrainSurp m xs u v ε) :
    (xs.length ≤ 2 ∧ ε = 0) ∨
      (xs.length = 1 ∧ ε = 1 ∧ 1 ≤ (xs.map Prod.snd).sum) := by
  rcases h with ⟨_, _, _, hcase, hsum⟩
  rcases hcase with hzero | ⟨hlen, rfl⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨hlen, rfl, hsum⟩

/-- Lemma 3.3, Claim 1. All grades of the shell are at most m under the stated bounds. -/
theorem grades (m u v ε : ℕ) (xs : List (List Edge × ℕ))
    (hu : u+1 ≤ m) (hv : v-1 ≤ m) (hlast : xs.length+1+ε ≤ m)
    (hx : ∀ p ∈ xs, ∀ e ∈ p.1, e.grade ≤ m) :
    ∀ e ∈ Shell xs u v ε, e.grade ≤ m :=
  shell_grades m u (v-1) ε xs hu hv hlast hx

/-- Lemma 3.3, Claim 2. The shell grading is connected and bounded by m. -/
theorem connected (m u v ε : ℕ) (xs : List (List Edge × ℕ))
    (hm : 3 ≤ m) (hu : 1 ≤ u ∧ u ≤ m-1) (hv : 1 ≤ v ∧ v ≤ m-1)
    (hx : ∀ p ∈ xs, Connected m p.1 p.2)
    (hcase : (xs.length ≤ 2 ∧ ε = 0) ∨
      (xs.length = 1 ∧ ε = 1 ∧ 1 ≤ (xs.map Prod.snd).sum)) :
    Connected m (Shell xs u v ε) ((xs.map Prod.snd).sum-ε) :=
  manuscript_shell m u v ε xs hm hu hv hx hcase

/-- Lemma 3.3, Claim 3. The shell surplus is the sum of the input surpluses minus ε. -/
theorem surplus (m u v ε : ℕ) (xs : List (List Edge × ℕ))
    (hm : 3 ≤ m) (hu : 1 ≤ u ∧ u ≤ m-1) (hv : 1 ≤ v ∧ v ≤ m-1)
    (hx : ∀ p ∈ xs, Connected m p.1 p.2)
    (hcase : (xs.length ≤ 2 ∧ ε = 0) ∨
      (xs.length = 1 ∧ ε = 1 ∧ 1 ≤ (xs.map Prod.snd).sum)) :
    credit (Shell xs u v ε)-1 = ((xs.map Prod.snd).sum : ℤ)-(ε : ℤ) := by
  have h := connected_surplus (connected m u v ε xs hm hu hv hx hcase)
  have he : ε ≤ (xs.map Prod.snd).sum := by
    rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl, he⟩ <;> omega
  rw [Nat.cast_sub he] at h
  omega

end KroneckerManuscriptShell
