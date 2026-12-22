import KroneckerAlgebraic.Examples

set_option autoImplicit false

/-! Executable exact-integer checks of Examples 2.18, 4.17, and 8.3.
For three arrows the recurrence in Lemma 4.7 acts entrywise on the counting matrices
as in (4.5) and (8.5).
This module does not claim a kernel-proved identification of the executable table
with `countingSystem`; the coverage record states that boundary explicitly. -/
namespace KroneckerAlgebraic.ExampleCounts
open KroneckerStack

def index (H L j h a d : Nat) : Nat := ((j * (H+1) + h) * L + a) * (H+1) + d

def entry (P : Array Nat) (H L j h a d : Nat) : Nat :=
  if j ≤ 4 && h ≤ H && a < L && d ≤ H then P[index H L j h a d]! else 0

/-- Dense dynamic programming, with no floating-point arithmetic.
Surplus never exceeds the number of edges; the d dimension is therefore H+1. -/
def table (W : Array Bool) (terms : Nat) : Array Nat := Id.run do
  let L := W.size
  let H := L * terms
  let mut P := Array.replicate (5 * (H+1) * L * (H+1)) 0
  for h in [1:H+1] do
    for j in [0:4] do
      for a in [0:L] do
        let last := W[(a+h-1) % L]!
        for d in [0:h+1] do
          let mut value := 0
          if j == 0 then
            if !last then
              for k in [0:4] do
                value := value + Nat.choose 3 k * entry P H L 1 (h-1) a (d+k)
          else
            if h == 1 && W[a]! && d == 0 then
              value := Nat.choose 3 j
            if last then
              if d > 0 then
                value := value + entry P H L j (h-1) a (d-1)
            else
              for k in [0:4] do
                value := value + Nat.choose 3 k * entry P H L (j+1) (h-1) a (d+k)
            for ell in [1:h] do
              for e in [0:d] do
                value := value + entry P H L j ell a e *
                  entry P H L 0 (h-ell) ((a+ell) % L) (d-1-e)
          P := P.set! (index H L j h a d) value
  return P

/-- The surplus-zero entries for whole periods in Examples 4.17 and 8.3. -/
def extractCounts (P : Array Nat) (L terms : Nat) : Array Nat :=
  ((List.range terms).map fun i => entry P (L * terms) L 0 (L * (i+1)) 0 0).toArray

/-- Compute the surplus-zero counts for the indicated number of periods. -/
def counts (W : Array Bool) (terms : Nat) : Array Nat :=
  extractCounts (table W terms) W.size terms

/-- Independent exhaustive enumeration of grades, using the production stack acceptor. -/
def gradedWords : List Bool → List (List Edge)
  | [] => [[]]
  | h :: rest => (List.range 4).flatMap fun k =>
      (gradedWords rest).map fun es => (if h then Edge.H k else Edge.V k) :: es

def acceptedWords (W : List Bool) : List (List Edge) :=
  (gradedWords W).filter fun es => accept 3 es == some 0

def bruteCount (W : List Bool) : Nat :=
  ((acceptedWords W).map KroneckerAlgebraic.Examples.colorWeight).sum

/-- For Example 4.17, compare the recurrence with the total weight of the accepted
words for one, two and three periods, enumerating grades from 0 to 3. For three
periods also compare the full list of accepted words with the displayed tuples.
Example 2.18 counts one copy of ENENN. Example 8.3 uses its first seven powers. -/
def checkTables (enTable wTable : Array Nat) : IO Unit := do
  let alternating := extractCounts enTable 2 3
  unless alternating == #[3,9,39] do throw <| IO.userError "Example 4.17 recurrence mismatch"
  for n in [1:4] do
    let W := (List.replicate n [true,false]).flatten
    unless bruteCount W == alternating[n-1]! do
      throw <| IO.userError "Example 4.17 independent enumeration mismatch"
  unless acceptedWords [true,false,true,false,true,false] ==
      [[.H 2,.V 0,.H 1,.V 0,.H 0,.V 2],
       [.H 3,.V 0,.H 0,.V 0,.H 0,.V 2],
       [.H 3,.V 0,.H 0,.V 1,.H 0,.V 1]] do
    throw <| IO.userError "Example 4.17 grading list is not exhaustive"
  let rational := extractCounts wTable 5 7
  unless rational == #[33,1712,141630,14591502,1711451612,218702781864,29702342619483] do
    throw <| IO.userError s!"Example 8.3 recurrence mismatch: {rational}"
  unless bruteCount [true,false,true,false,false] == rational[0]! do
    throw <| IO.userError "Example 2.18 independent one-period enumeration mismatch"
  unless acceptedWords [true,false,true,false,false] ==
      [[.H 2,.V 0,.H 1,.V 0,.V 1],
       [.H 3,.V 0,.H 0,.V 0,.V 1],
       [.H 3,.V 0,.H 0,.V 1,.V 0]] do
    throw <| IO.userError "Example 2.18 grading list is not exhaustive"
  IO.println s!"PASS: alternating counts {alternating}; exhaustive gradings through length six"
  IO.println s!"PASS: rational counts {rational}; independent one-period enumeration"

/-- Standalone count check. The example audit shares these two tables with the
intermediate coefficient checks. -/
def check : IO Unit :=
  checkTables (table #[true,false] 3) (table #[true,false,true,false,false] 7)

end KroneckerAlgebraic.ExampleCounts
