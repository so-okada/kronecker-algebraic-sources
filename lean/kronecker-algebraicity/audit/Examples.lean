import KroneckerAlgebraic.HankelExamples
import KroneckerAlgebraic.ExampleCounts

/-! Finite numerical assertions in the nine examples of kronecker-algebraic.tex.
Indices in the examples start at 1 for edges and at 0 for boundaries. The
tests compute prefix data directly from Definition 2.6 and compare them with
the stack acceptance test. Figure data are in PDF text order, including ticks.
Figure 9 uses rational enclosures for the seven logarithmic ordinates.
The executable checks supplement the proofs in Examples and HankelExamples. -/

#print axioms KroneckerAlgebraic.Examples.cycle_five
#print axioms KroneckerAlgebraic.Examples.root_debt
#print axioms KroneckerAlgebraic.Examples.single_edge
#print axioms KroneckerAlgebraic.Examples.node_precursors
#print axioms KroneckerAlgebraic.Examples.node_extension
#print axioms KroneckerAlgebraic.Examples.alternating_gradings
#print axioms KroneckerAlgebraic.Examples.rational_gradings
#print axioms KroneckerAlgebraic.Examples.coefficient_lengths
#print axioms KroneckerAlgebraic.Examples.hankel_leading
#print axioms KroneckerAlgebraic.Examples.hankel_minors
#print axioms KroneckerAlgebraic.Examples.hankel_log_convex

set_option autoImplicit false
namespace KroneckerAlgebraic.ExampleNumerics
open KroneckerStack ExampleCounts

private def checkEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) :
    IO Unit := do
  unless actual == expected do
    throw <| IO.userError s!"{name}: got {repr actual}, expected {repr expected}"

private def requireTrue (name : String) (ok : Bool) : IO Unit :=
  checkEq name ok true

private def w : List Bool := [true, false, true, false, false]
private def en : List Bool := [true, false]
private def node : List Nat := [2,0,1,0,0]
private def colors : List Nat := [2,1,3,1,1]

private def positions (u : List Bool) (dir : Bool) : List Nat :=
  ((List.range u.length).filter fun i => u[i]! == dir).map (· + 1)

private def gradesOn (u : List Bool) (g : List Nat) (dir : Bool) : List Nat :=
  (positions u dir).map fun r => g[r-1]!

-- Signed differences are necessary, including for the rejected candidates.
private def height (u : List Bool) (g : List Nat) (k : Nat) : Int :=
  Int.ofNat (gradesOn (u.take k) g true).sum - Int.ofNat ((u.take k).count false)

private def balance (u : List Bool) (g : List Nat) (k : Nat) : Int :=
  Int.ofNat ((u.take k).count true) - Int.ofNat (gradesOn (u.take k) g false).sum

private def boundaries (u : List Bool) (g : List Nat) (r : Nat) : List Nat :=
  (List.range r).filter fun k => decide (height u g k ≤ height u g r)

private def owner (u : List Bool) (g : List Nat) (r : Nat) : Nat :=
  (boundaries u g r).getLast! + 1

private def assigned (u : List Bool) (g : List Nat) (i : Nat) : List Nat :=
  (positions u false).filter fun r => owner u g r == i

private def debt (u : List Bool) (g : List Nat) (i : Nat) : Int :=
  Int.ofNat g[i-1]! - Int.ofNat (assigned u g i).length

private def edges (u : List Bool) (g : List Nat) : List Edge :=
  (u.zip g).map fun p => if p.1 then .H p.2 else .V p.2

private def accepted (u : List Bool) : List (List Nat) :=
  (acceptedWords u).map fun es => es.map fun e => e.grade

private def traceRow (name : String) (u : List Bool) (g : List Nat)
    (hs : List Int) (ps : List Nat) (bs : List Int) (weight surplus : Nat) : IO Unit := do
  checkEq (name ++ " grade count") g.length u.length
  checkEq (name ++ " heights") ((List.range (u.length+1)).map (height u g)) hs
  checkEq (name ++ " balances") ((List.range u.length).map fun i => balance u g (i+1)) bs
  requireTrue (name ++ " nonnegative heights") (hs.all fun h => decide (0 ≤ h))
  let vs := positions u false
  checkEq (name ++ " precursors") (vs.map (owner u g)) ps
  for r in vs do
    let i := owner u g r
    requireTrue (name ++ " owner and node inequality")
      (decide (i < r) && u[i-1]! && decide (balance u g i ≤ balance u g r))
  for i in positions u true do
    checkEq (name ++ " assignments") (debt u g i) 0
  checkEq (name ++ " horizontal sum") (gradesOn u g true).sum vs.length
  checkEq (name ++ " vertical sum") ((gradesOn u g false).sum + surplus + 1) (u.count true)
  checkEq (name ++ " root end") (assigned u g 1).getLast! u.length
  checkEq (name ++ " surplus") (balance u g u.length - 1) (Int.ofNat surplus)
  checkEq (name ++ " stack") (accept 3 (edges u g)) (some surplus)
  checkEq (name ++ " binomial product") (Examples.colorWeight (edges u g)) weight

/-- Example 2.18. The two branches for the third grade and every row of the table. -/
private def rational : IO Unit := do
  let rows := accepted w
  checkEq "2.18 E" (positions w true) [1,3]
  checkEq "2.18 N" (positions w false) [2,4,5]
  checkEq "2.18 grades" rows [[2,0,1,0,1],[3,0,0,0,1],[3,0,0,1,0]]
  for g in rows do
    checkEq "2.18 first and last" [owner w g 2, owner w g 5] [1,1]
    requireTrue "2.18 root" (decide (2 ≤ g[0]!) && g[1]! == 0 && decide (g[2]! ≤ 1))
    checkEq "2.18 third grade" (g[2]! == 1) (owner w g 4 == 3)
    checkEq "2.18 vertical split" (g[3]! + g[4]!) 1
    if g[2]! == 1 then
      checkEq "2.18 child" [g[3]!,g[4]!] [0,1]
    else
      checkEq "2.18 root owns fourth" (owner w g 4) 1
  traceRow "2.18/1" w rows[0]! [0,2,1,2,1,0] [1,3,1] [1,1,2,2,1] 27 0
  traceRow "2.18/2" w rows[1]! [0,3,2,2,1,0] [1,1,1] [1,1,2,2,1] 3 0
  traceRow "2.18/3" w rows[2]! [0,3,2,2,1,0] [1,1,1] [1,1,2,1,1] 3 0
  checkEq "2.18 total" (bruteCount w) 33

private def cycle (a h : Nat) : List Nat :=
  (List.range (h+1)).map fun i => (a+i) % w.length

private def point (u : List Bool) : Int × Int :=
  (Int.ofNat (u.count true), Int.ofNat (u.count false))

private def slice (a h : Nat) : List Bool := ((w ++ w).drop a).take h

/-- Examples 2.21, 2.30, 2.38 and 2.43. Check every translated vertex, not only the endpoint. -/
private def subpath (a h copies : Nat) (offset : Int × Int) (v : List Bool) : IO Unit := do
  checkEq "repetitions" ((a+h+w.length-1) / w.length) copies
  checkEq "orientations" (slice a h) v
  checkEq "length" v.length h
  let u := (List.replicate copies w).flatten
  for i in [0:h+1] do
    let z := point (u.take (a+i))
    checkEq "translation" (z.1 + offset.1, z.2 + offset.2) (point (v.take i))

private def paths : IO Unit := do
  checkEq "2.21 length" w.length 5
  checkEq "2.21 quotient" (7 / w.length) 1
  checkEq "2.21 remainder" (7 - w.length * (7 / w.length)) 2
  checkEq "2.21 successors" (cycle 0 5) [0,1,2,3,4,0]
  checkEq "2.21 arrows" ((List.range 5).map fun i => (i,(i+1)%w.length,w[i]!))
    [(0,1,true),(1,2,false),(2,3,true),(3,4,false),(4,0,false)]
  checkEq "2.30 period displacement" (point w) (2,3)
  checkEq "2.30 vertices" (cycle 3 4) [3,4,0,1,2]
  checkEq "2.30 arrows" ((cycle 3 4).zip (cycle 3 4).tail) [(3,4),(4,0),(0,1),(1,2)]
  subpath 3 4 2 (-2,-1) [false,false,true,false]
  subpath 0 2 1 (0,0) en
  subpath 2 1 1 (-1,-1) [true]
  checkEq "2.43 vertices" (cycle 2 1) [2,3]
  checkEq "2.43 color indices" ((List.range (Nat.choose 3 2)).map (· + 1)) [1,2,3]

/-- Example 2.38. Include the completed case and both strictly positive debts. -/
private def roots : IO Unit := do
  checkEq "2.38 endpoints" (cycle 0 2) [0,1,2]
  for j in [0:3] do
    let g := [j+1,0]
    checkEq "2.38 heights" ((List.range 3).map (height en g)) [0,Int.ofNat (j+1),Int.ofNat j]
    checkEq "2.38 boundaries" (boundaries en g 2) [0]
    checkEq "2.38 precursor" (owner en g 2) 1
    checkEq "2.38 balances" [balance en g 1,balance en g 2] [1,1]
    checkEq "2.38 debt" (debt en g 1) (Int.ofNat j)
    checkEq "2.38 color count" (Examples.colorWeight (edges en g)) (if j == 2 then 1 else 3)
    checkEq "2.38 relative balance" (balance en g 2 - 1) 0
    requireTrue "2.38 bound" (decide (0 ≤ balance en g 2 - 1 ∧ balance en g 2 - 1 ≤ 2-1))
  traceRow "2.38 completed" en [1,0] [0,1,0] [1] [1,1] 3 0

private def cuts : List Nat :=
  let child := ((positions w true).filter fun i => i != 1 && node[i-1]! > 0).getLast!
  [1,child-1,(assigned w node child).getLast!, (assigned w node 1).getLast!]

/-- Example 3.16. Prefix sets, admissible colors, root, child, and all cut blocks. -/
private def cutBlocks : IO Unit := do
  traceRow "3.16" w node [0,2,1,2,1,0] [1,3,1] [1,1,2,2,2] 9 1
  checkEq "3.16 boundaries" ((positions w false).map (boundaries w node)) [[0],[0,2],[0]]
  checkEq "3.16 assigned edges" ((positions w true).map (assigned w node)) [[2,5],[4]]
  let rootsOfNodes := (positions w true).filter fun i =>
    node[i-1]! > 0 && (assigned w node i).length == node[i-1]!
  checkEq "3.16 roots" rootsOfNodes [1,3]
  checkEq "3.16 node ends" (rootsOfNodes.map fun i => (assigned w node i).getLast!) [5,4]
  checkEq "3.16 possible children" (rootsOfNodes.filter fun i => decide (2 ≤ i)) [3]
  checkEq "3.16 multiplicities" (node.map (Nat.choose 3)) [3,1,3,1,1]
  checkEq "3.16 colors" colors.length w.length
  for i in [0:w.length] do
    requireTrue "3.16 admissible colors" (decide (1 ≤ colors[i]! ∧ colors[i]! ≤ Nat.choose 3 node[i]!))
  checkEq "3.16 cuts" cuts [1,2,4,5]
  let ranges := cuts.zip cuts.tail
  checkEq "3.16 blocks" ranges [(1,2),(2,4),(4,5)]
  let parts := ((0,1) :: ranges).map fun p =>
    (((w.zip node).zip colors).drop p.1).take (p.2-p.1)
  checkEq "3.16 restricted words" parts
    [[((true,2),2)], [((false,0),1)], [((true,1),3),((false,0),1)], [((false,0),1)]]
  checkEq "3.16 concatenation" parts.flatten ((w.zip node).zip colors)
  for i in [1,4] do
    checkEq "3.16 north adjacency" (slice i 1) [false]
    checkEq "3.16 vertical block" (owner w node (i+1)) 1
  checkEq "3.16 block endpoints" (ranges.map fun p => (p.1%w.length,p.2%w.length))
    [(1,2),(2,4),(4,0)]
  checkEq "3.16 child" (accept 3 (edges (slice 2 2) ((node.drop 2).take 2))) (some 0)

/-- Example 3.38. Recompute the two debts from the restricted precursor map. -/
private def extensionData : IO Unit := do
  let u := w.take 4
  let g := node.take 4
  checkEq "3.38 grades" g [2,0,1,0]
  checkEq "3.38 balances" ([1,2,3,4].map (balance u g)) [1,1,2,2]
  checkEq "3.38 precursors" ((positions u false).map (owner u g)) [1,3]
  checkEq "3.38 debts" ((positions u true).map (debt u g)) [1,0]
  checkEq "3.38 relative balance" (balance u g 4 - 1) 1
  checkEq "3.38 inverse data" (u.length % w.length,node[4]!,colors[4]!) (4,0,1)
  checkEq "3.38 appended edge" (cycle u.length 1) [4,0]
  checkEq "3.38 extension" (((u.zip g).zip (colors.take 4)) ++ [((false,0),1)])
    ((w.zip node).zip colors)
  checkEq "3.38 final root debt" (debt w node 1) 0

/-- Example 4.17. Enumerate the full grade range for each of the three powers. -/
private def alternating : IO Unit := do
  let u := en ++ en
  let v := u ++ en
  checkEq "4.17 first two powers" [accepted en, accepted u] [[[1,0]],[[2,0,0,1]]]
  let rows := accepted v
  checkEq "4.17 third power" rows [[2,0,1,0,0,2],[3,0,0,0,0,2],[3,0,0,1,0,1]]
  for n in [1:4] do
    let s := (List.replicate n en).flatten
    checkEq "4.17 odd indices" (positions s true) ((List.range n).map fun i => 2*i+1)
    checkEq "4.17 even indices" (positions s false) ((List.range n).map fun i => 2*i+2)
    for g in accepted s do
      checkEq "4.17 even sum" (gradesOn s g false).sum (n-1)
      checkEq "4.17 outside assignments" [owner s g 2,owner s g (2*n),g[1]!] [1,1,0]
  for g in rows do
    let p := owner v g 4
    checkEq "4.17 sum" (g[3]! + g[5]!) 2
    requireTrue "4.17 alternatives" (p == 1 || p == 3)
    checkEq "4.17 fourth balance" (balance v g 4) (2 - Int.ofNat g[3]!)
    requireTrue "4.17 bound" (decide ((if p == 3 then 2 else 1) ≤ balance v g 4))
    checkEq "4.17 odd grades" (gradesOn v g true) (if p == 3 then [2,1,0] else [3,0,0])
    requireTrue "4.17 fourth grade" (if p == 3 then g[3]! == 0 else decide (g[3]! ≤ 1))
  traceRow "4.17/1" en [1,0] [0,1,0] [1] [1,1] 3 0
  traceRow "4.17/2" u [2,0,0,1] [0,2,1,1,0] [1,1] [1,1,2,1] 9 0
  traceRow "4.17/3" v rows[0]! [0,2,1,2,1,1,0] [1,3,1] [1,1,2,2,3,1] 27 0
  traceRow "4.17/4" v rows[1]! [0,3,2,2,1,1,0] [1,1,1] [1,1,2,2,3,1] 3 0
  traceRow "4.17/5" v rows[2]! [0,3,2,2,1,1,0] [1,1,1] [1,1,2,1,2,1] 9 0
  checkEq "4.17 powers and next exponent" ([1,2,3,4].map fun n => en.length*n) [2,4,6,8]
  checkEq "4.17 coefficients" ([en,u,v].map bruteCount) [3,9,39]

-- Reconstruct each polynomial by sending a monomial to all its destinations.
-- The production table instead looks up the sources of one output coefficient.
private def addTerm (p : Array Nat) (d x : Nat) : Array Nat :=
  if x == 0 then p else p.set! d (p[d]! + x)

/-- Examples 4.17 and 8.3. Check every stored coefficient, including the
zero constant row, sentinel debt 4 and all degrees above the edge length. -/
private def checkTable (word : List Bool) (terms : Nat) (P : Array Nat) : IO Unit := do
  let L := word.length
  let H := L * terms
  let get := entry P H L
  checkEq "coefficient table size" P.size (5*(H+1)*L*(H+1))
  for h in [0:H+1] do
    for a in [0:L] do
      for j in [0:5] do
        let mut poly := Array.replicate (H+2) (0 : Nat)
        if h == 1 && 0 < j && j ≤ 3 && word[a]! then
          poly := poly.set! 0 (Nat.choose 3 j)
        if h ≥ 2 && j ≤ 3 then
          let lastE := word[(a+h-1)%L]!
          for d in [0:h] do
            if lastE then
              if j > 0 then poly := addTerm poly (d+1) (get j (h-1) a d)
            else
              for k in [0:4] do
                if k ≤ d then
                  poly := addTerm poly (d-k) (Nat.choose 3 k * get (j+1) (h-1) a d)
          if j > 0 then
            for t in [1:h] do
              for e in [0:t+1] do
                let x := get j t a e
                if x != 0 then
                  for f in [0:h-t+1] do
                    let y := get 0 (h-t) ((a+t)%L) f
                    poly := addTerm poly (e+f+1) (x*y)
        for d in [0:H+2] do
          unless poly[d]! == get j h a d do
            throw <| IO.userError s!"recurrence mismatch at L={L}, h={h}, a={a}, j={j}, d={d}"
  IO.println s!"PASS: {P.size} coefficients, lengths 0 through {H}, period {L}"

-- Figure 9 in Example 8.3. The PDF reader compares these decimal strings
-- with the exact operands in the drawing stream embedded in the manuscript.
private def plotTicksX : String := "63.965882 114.643088 165.320294 215.9975 266.674706 317.351912 368.029118"
private def plotTicksY : String := "40.7 85.334654 129.969308 174.603962 219.238616 263.87327 308.507924 353.142578"
private def plotMoveX : String := "63.9658823529 50.6772058824 50.6772058824 50.6772058824 50.6772058824 50.6772058824 50.6772058824"
private def plotMoveY : String := "71.9130810554 35.251646277 39.4173605995 41.3761150292 42.5337712049 43.2989329061 43.8425455781"
private def plotCurveX : String := "63.965882 114.643088 165.320294 215.9975 266.674706 317.351912 368.029118"
private def plotCurveY : String := "71.913081 107.164727 146.582088 187.958203 230.491974 273.790907 317.633453"
private def plotChordX : String := "63.965882 368.029118"
private def plotChordY : String := "71.913081 317.633453"

-- All coordinates in this figure are positive decimals with a decimal point.
private def plotDecimals (row : String) (size : Nat) : IO (Array Rat) := do
  let fields := row.splitOn " "
  checkEq "Figure 9 row length" fields.length size
  let mut data : Array Rat := #[]
  for tokenStr in fields do
    let [a, b] := tokenStr.splitOn "." | throw <| IO.userError s!"Figure 9 decimal: {tokenStr}"
    let some n := (a ++ b).toNat? | throw <| IO.userError s!"Figure 9 digits: {tokenStr}"
    data := data.push ((n : Rat) / (10 : Rat)^b.length)
  return data

/-- Lower and upper bounds for log ((1+z)/(1-z)) for 0 ≤ z ≤ 1/3.
After twelve odd powers the remainder is the integral from 0 to z of
2 t^24 / (1-t^2). Bound the reciprocal factor by 1 / (1-z^2). -/
private def logPart (z : Rat) : Rat × Rat := Id.run do
  let zz := z * z
  let mut powZ := z
  let mut lo : Rat := 0
  for j in [0:12] do
    lo := lo + 2 * powZ / (2 * (j : Rat) + 1)
    powZ := powZ * zz
  return (lo, lo + 2 * powZ / (25 * (1 - zz)))

-- Check the entire vertical interval in a disk of radius 0.000002 PDF points.
-- Squared distance on the interval takes its maximum at one of its two ends.
private def plotFits (x lo hi px py : Rat) : Bool :=
  let dx := px - x
  let d₀ := py - lo
  let d₁ := py - hi
  let eps : Rat := 2 / 1000000
  decide (lo ≤ hi ∧ dx*dx + d₀*d₀ ≤ eps*eps ∧ dx*dx + d₁*d₁ ≤ eps*eps)

/-- Figure 9. Check the seven markers, all polyline vertices and both chord
endpoints against log of the seven counts from the shared recurrence table. -/
private def checkLogPlot (counts : Array Nat) : IO Unit := do
  let start ← IO.monoMsNow
  checkEq "Figure 9 count" counts.size 7
  let xs ← plotDecimals plotTicksX 7
  let ys ← plotDecimals plotTicksY 8
  let mx ← plotDecimals plotMoveX 7
  let my ← plotDecimals plotMoveY 7
  let vx ← plotDecimals plotCurveX 7
  let vy ← plotDecimals plotCurveY 7
  let cx ← plotDecimals plotChordX 2
  let cy ← plotDecimals plotChordY 2
  -- The tick labels are 1 through 7 and 0, 5, ..., 35.
  let xStep := (xs[6]! - xs[0]!) / 6
  let yStep := (ys[7]! - ys[0]!) / 35
  requireTrue "Figure 9 axis order" (decide (0 < xStep ∧ 0 < yStep))
  for i in [0:8] do
    checkEq "Figure 9 y tick" ys[i]! (ys[0]! + 5 * (i : Rat) * yStep)
  let logTwo := logPart (1 / 3)
  let mut x : Rat := 0
  let mut y : Rat := 0
  for i in [0:7] do
    let label := s!"Figure 9, n={i+1}"
    let tx := xs[0]! + (i : Rat) * xStep
    checkEq (label ++ " x tick") xs[i]! tx
    let c := counts[i]!
    let k := Nat.log2 c
    let b := (2 : Nat)^k
    requireTrue (label ++ " range reduction") (decide (0 < b ∧ b ≤ c ∧ c < 2*b))
    let z := ((c : Rat) - (b : Rat)) / ((c : Rat) + (b : Rat))
    requireTrue (label ++ " series domain") (decide (0 ≤ z ∧ z ≤ (1 : Rat) / 3))
    let part := logPart z
    let lo := ys[0]! + yStep * ((k : Rat) * logTwo.1 + part.1)
    let hi := ys[0]! + yStep * ((k : Rat) * logTwo.2 + part.2)
    requireTrue (label ++ " interval width") (decide (0 ≤ hi - lo ∧ hi - lo < (1 : Rat) / 10000000000))
    -- PDF marker translations accumulate. Stroke vertices are absolute.
    x := x + mx[i]!
    y := y + my[i]!
    requireTrue (label ++ " marker") (plotFits tx lo hi x y)
    requireTrue (label ++ " polyline") (plotFits tx lo hi vx[i]! vy[i]!)
    if i == 0 || i == 6 then
      requireTrue (label ++ " chord") (plotFits tx lo hi cx[i / 6]! cy[i / 6]!)
    requireTrue (label ++ " displaced marker accepted")
      (!(plotFits tx lo hi x (y + (1 : Rat) / 100000)))
  let finish ← IO.monoMsNow
  IO.println s!"PASS: Figure 9 rational log bounds for 7 markers, 7 vertices and 2 chord endpoints in {finish - start} ms"

/-- Example 8.3. The run, the two presentations of its coefficients, the
Hankel block and the finite comparisons of consecutive log slopes. -/
private def hankel : IO Unit := do
  let runs := [1,2].map fun i : Nat => (i*3)/2 - ((i-1)*3)/2
  checkEq "8.3 run lengths" runs [1,2]
  checkEq "8.3 word" (runs.flatMap fun n => true :: List.replicate n false) w
  checkEq "8.3 dimensions" (w.count false,w.count true,w.length) (3,2,5)
  checkEq "8.3 coefficient lengths" ((List.range 7).map fun i => (i+1)*w.length)
    [5,10,15,20,25,30,35]
  checkEq "8.3 binomial weights" ((List.range 4).map (Nat.choose 3)) [1,3,3,1]
  let enTable := table en.toArray 3
  let wTable := table w.toArray 7
  checkTables enTable wTable
  checkTable en 3 enTable
  checkTable w 7 wTable
  let c := extractCounts wTable w.length 7
  checkEq "8.3 seven coefficients" c.toList
    [33,1712,141630,14591502,1711451612,218702781864,29702342619483]
  checkEq "8.3 block" ((List.range 4).map fun i => (List.range 4).map fun j => c[i+j]!)
    [[33,1712,141630,14591502],[1712,141630,14591502,1711451612],
     [141630,14591502,1711451612,218702781864],[14591502,1711451612,218702781864,29702342619483]]
  let groups := [1,2,3,4].map fun k => (Nat.choose 4 k)^2
  checkEq "8.3 minors by order" groups [16,36,16,1]
  checkEq "8.3 all nonempty minors" groups.sum 69
  requireTrue "8.3 log domain" (c.toList.all fun x => decide (0 < x))
  for n in [2:7] do
    requireTrue "8.3 strict ratio increase" (decide (c[n-1]!^2 < c[n-2]! * c[n]!))
  checkLogPlot c

private def ticks (u : List Bool) : List Nat :=
  -- Even the single horizontal edge is drawn on a unit square.
  List.range (max 1 (u.count true) + 1) ++ List.range (max 1 (u.count false) + 1)

private def figure (name : String) (printed actual : List Nat) : IO Unit :=
  checkEq ("figure " ++ name) actual printed

/-- Numeric labels of the nine included figures, in the order of their PDF
text objects. The source audit reads each literal list and the PDF separately. -/
private def figures : IO Unit := do
  let twice := w ++ w
  let axis := ticks w
  let labels := cycle 0 w.length
  let grade := 2
  let full := node
  let short := node.take 4
  figure "cycle-positions" [0,1,2,0,1,2,3,0,1,2,3,4,0,2,0,1,2,3,4,0,1,2,3,4,5,6,0,1,2,3,4,0,1,2,3,4,0,2]
    (axis ++ labels ++ [(w.drop 3).length] ++ ticks twice ++ cycle 0 twice.length ++
      [twice.length / w.length])
  figure "cycle-quiver" [0,1,2,3,4] (List.range w.length)
  figure "power-subpath" [0,1,2,3,4,0,1,2,3,4,5,6,0,1,2,3,4,0,1,2,3,4,0,3,7,2,0,1,0,1,2,3,3,4,0,1,2,3,4]
    (ticks twice ++ cycle 0 twice.length ++ [3,3+4,(3+4+w.length-1)/w.length] ++
      ticks (slice 3 4) ++ cycle 3 4 ++ [3,(slice 3 4).length])
  figure "root-debt-en" [0,1,0,1,1,0,0,0,1,0,1,2,0,1,0,1,0,1,3,0,2]
    ((List.range 3).flatMap fun j => ticks en ++ [j+1,0,(debt en [j+1,0] 1).toNat])
  figure "single-edge" [0,1,2,0,1,2,3,0,1,2,3,4,0,3,0,1,0,1,2,3,2,2,1]
    (axis ++ labels ++ [2+1] ++ ticks (slice 2 1) ++ cycle 2 1 ++ [grade,2,(slice 2 1).length])
  figure "node-cuts" [0,1,2,0,1,2,3,2,0,1,0,0,0,1,2,3] (axis ++ full ++ List.range cuts.length)
  figure "root-debt-extensions" [0,1,2,0,1,2,3,2,0,1,0,1,0,1,2,0,1,2,3,2,0,1,0,0,0]
    (axis ++ short ++ [(debt (w.take 4) short 1).toNat] ++ axis ++ full ++ [(debt w full 1).toNat])
  figure "alternating-path" [0,1,2,3,0,1,2,3,3] (ticks (en ++ en ++ en) ++ [3])
  figure "rational-run-log-counts" [1,2,3,4,5,6,7,0,5,10,15,20,25,30,35,3,3,2]
    (((List.range 7).map (· + 1)) ++ ((List.range 8).map (· * 5)) ++ [3,w.count false,w.count true])

/-- Execute the finite computations for all nine manuscript examples. -/
def check : IO Unit := do
  let start ← IO.monoMsNow
  rational
  paths
  roots
  cutBlocks
  extensionData
  alternating
  hankel
  figures
  let elapsed ← IO.monoMsNow
  IO.println s!"Example computations took {elapsed - start} ms"
  IO.println "PASS: intermediate calculations in nine examples and numerical labels in nine figures"

end KroneckerAlgebraic.ExampleNumerics

#eval KroneckerAlgebraic.ExampleNumerics.check
