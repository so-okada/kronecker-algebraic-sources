import KroneckerColoring

/-! A relative encoding of reachable stack states, checked against the two literal
steps in KroneckerStack. Each frame stores one less than its positive debt
and the increment over its parent's baseline. -/
set_option autoImplicit false
namespace WeistAdjacent
open KroneckerStack KroneckerColoring

abbrev Frames := List (ℕ × ℕ)
abbrev Position := ℕ × Frames

def base : Frames → ℤ
  | [] => 1
  | (_,u)::l => base l + u

def nodes : Frames → List Node
  | [] => []
  | (d,u)::l => ⟨d+1, base l + u⟩ :: nodes l

def decode (p : Position) : State := ⟨base p.2 + p.1, nodes p.2⟩

def resumeFrame (k u s : ℕ) (l : Frames) : Position :=
  match k with
  | 0 => (u+s,l)
  | d+1 => (s,(d,u)::l)

def firstPair : ℕ → ℕ → Option Position
  | 0, _ => none
  | k+1, 0 => some (resumeFrame k 0 0 [])
  | _+1, _+1 => none

def nextPair : Position → ℕ → ℕ → Option Position
  | (_,[]), _, _ => none
  | (s,(d,u)::l), 0, j =>
    if j ≤ s+1 then some (resumeFrame d u (s+1-j) l) else none
  | (s,(d,u)::l), k+1, 0 => some (resumeFrame k (s+1) 0 ((d,u)::l))
  | (_,_::_), _+1, _+1 => none

theorem pair_correct (p : Position) (i j : ℕ) :
    execute [.H i, .V j] (decode p) = (nextPair p i j).map decode := by
  rcases p with ⟨s, _ | ⟨⟨d,u⟩,l⟩⟩
  · simp [execute, step, decode, nodes, nextPair]
  cases i with
  | zero =>
    by_cases h : j ≤ s+1
    · have hb : base l + u ≤ base l + u + s + 1 - j := by omega
      cases d <;> simp [nextPair, h, execute, decode, nodes, base, step, hb, resumeFrame,
        Nat.cast_sub h] <;> ring
    · have hb : ¬ (base l + u ≤ base l + u + s + 1 - j) := by omega
      simp [nextPair, h, execute, decode, nodes, base, step, hb]
  | succ k =>
    cases j with
    | zero =>
      cases k <;> simp [nextPair, execute, decode, nodes, base, step, resumeFrame,
        add_assoc]
    | succ j =>
      simp [nextPair, execute, decode, nodes, base, step]

def won (p : Position) : Prop := p = (0,[])

theorem decode_won (p : Position) :
    decode p = ⟨(0:ℤ)+1, []⟩ ↔ won p := by
  rcases p with ⟨s, _ | ⟨⟨d,u⟩,l⟩⟩ <;> simp [won, decode, base, nodes]

def finishes (p : Option Position) (es : List Edge) : Prop :=
  (p.map decode).bind (execute es) = some ⟨(0:ℤ)+1, []⟩

theorem finishes_cons (p : Position) (i j : ℕ) (es : List Edge) :
    finishes (some p) (.H i :: .V j :: es) ↔ finishes (nextPair p i j) es := by
  change execute ([.H i, .V j] ++ es) (decode p) = _ ↔ _
  rw [execute_append, pair_correct]
  rfl

theorem first_correct (i j : ℕ) (es : List Edge) :
    NodeRun (.H i :: .V j :: es) 0 ↔ finishes (firstPair i j) es := by
  cases i with
  | zero => simp [NodeRun, finishes, firstPair]
  | succ k =>
    have hv : step ⟨1, [⟨k+1,1⟩]⟩ (.V j) = (firstPair (k+1) j).map decode := by
      cases j with
      | zero => cases k <;> simp [step, firstPair, decode, base, nodes, resumeFrame]
      | succ j =>
        simp [step, firstPair]
        omega
    simp [NodeRun, finishes, execute, hv, eq_comm]

end WeistAdjacent
