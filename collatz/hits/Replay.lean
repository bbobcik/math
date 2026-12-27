import Std

/-! Independent finite calculations for the appendices. No theorem in
Hits imports this executable. Failed comparisons terminate the run. -/

namespace Replay

def requireEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw <| IO.userError s!"{label} expected {repr expected}, obtained {repr actual}"
  IO.println s!"{label}  {repr actual}"

def hit (x : Nat) : Nat := if x &&& (x >>> 1) &&& (x >>> 2) == 0 then 0 else 1

def gap (x : Nat) : Nat :=
  let a := 3*x+1
  (a - (a &&& (a-1))).log2

/-- Solve 3z + 1 = 2^g x at precision h. The unique multiple
of three among the three lifts gives the required quotient. -/
def inv (x g h : Nat) : Nat :=
  let m := 1 <<< h
  let a := ((x <<< g)-1) % m
  if a%3 == 0 then a/3 else if (a+m)%3 == 0 then (a+m)/3 else (a+2*m)/3

def prev (p : Nat) := if p == 0 then 0 else if p == 1 then 3 else p-1
def expected (p : Nat) := if p == 1 then 1 else 2

def exits (p : Nat) : IO Unit := do
  let mut seen := 0
  let mut before : Int := -100
  let mut peak : Int := -100
  let mut wait := 0
  for i in [:262144] do
    let y := 2*i+1
    if gap y == expected p then continue
    seen := seen+1
    let mut x := y
    let mut h := 19
    let mut phase := p
    let mut q : Int := 0
    for _ in [:30] do
      phase := prev phase
      let g := expected phase
      h := min 49 (h+g)
      x := inv x g h
      q := q+2-g-hit x
    before := max before q
    peak := max peak q
    x := y
    h := 19
    for j in [:8] do
      if q ≤ -6 then break
      if h == 0 then throw <| IO.userError s!"precision at {y}"
      let g := min h (gap x)
      q := q+2-g-hit x
      peak := max peak q
      wait := max wait (j+1)
      h := h-g
      x := ((3*x+1) >>> g) % (1 <<< h)
    if q > -6 then throw <| IO.userError s!"late loss at {y}"
  requireEq s!"departure {p}" (seen,before,peak,wait)
    #[(196608,-3,-2,8),(131072,-5,-5,1),(196608,-3,-3,6),(196608,-5,-4,7)][p]!

def allowed (phase y h : Nat) : Bool := Id.run do
  let mut p := phase
  let mut x := y
  for _ in [:30] do
    if (hit x == 1) != (p == 3) then return false
    p := prev p
    x := inv x (expected p) h
  return true

/-- Refine only after testing the previous precision. A visible
unwanted triple can never disappear at higher precision. -/
def endings (p : Nat) : IO Unit := do
  let mut live := #[#[1,43,33][p]!]
  for h in [7:50] do
    let mut more := #[]
    for x in live do
      for y in #[x,x+(1 <<< (h-1))] do
        if allowed p y h then more := more.push y
    live := more
  let mut freq := #[0,0,0,0,0]
  let mut common := 49
  for x in live do
    let diff := (5*x+2^49-#[5,23,37][p]!) % 2^49
    if diff != 0 then common := min common (diff-(diff &&& (diff-1))).log2
    let mut y := x
    let mut h := 49
    let mut gaps := #[]
    for _ in [:11] do
      let g := gap y
      if g ≥ h then throw <| IO.userError s!"undetermined next gap at {x}"
      gaps := gaps.push g
      h := h-g
      y := ((3*y+1) >>> g) % (1 <<< h)
    if p == 0 then
      unless (gaps.extract 0 9).all (· == 2) do throw <| IO.userError "constant tail"
      let i := #[(2,2),(2,4),(2,3),(2,1),(3,2)].idxOf (gaps[9]!,gaps[10]!)
      if i ≥ 5 then throw <| IO.userError "unexpected last pair"
      freq := freq.modify i (·+1)
    else
      for j in [:11] do
        unless gaps[j]! == expected (1+(p-1+j)%3) do throw <| IO.userError "periodic tail"
  if p == 0 then requireEq "final pairs" freq #[6002,13,28,11,17]
  requireEq s!"ending {p}" (live.size,common) #[(6071,20),(112,40),(146,39)][p]!

def recovery : IO Unit := do
  let mut peak := 0
  let mut small := 0
  let mut longest := 0
  for i in [1:65536] do
    let start := 2*i+1
    let mut x := start
    let mut j := 0
    let mut n := 0
    for _ in [:130] do
      let g := gap x
      j := j+g
      x := (3*x+1) >>> g
      n := n+1
      peak := max peak x
      if start < 7000 then small := max small x
      if x == 1 then break
    unless x == 1 && 2^(2*j) < 2*(3^n*start)^2 do throw <| IO.userError s!"small start {start}"
    longest := max longest n
  requireEq "small starts" (longest,peak,small) (130,827370449,2717873)
  let d := (Array.range 164).map fun i => (3^i : Nat).log2
  let mut steps := 0
  let mut cuts := 0
  let mut exceptions := 0
  for i in [1:small/2+1] do
    let start := 2*i+1
    let mut x := start
    let mut j := 0
    let mut f := 0
    for n in [1:164] do
      if x == 1 then break
      f := f+hit (x%2^49)
      let g := gap x
      j := j+g
      x := (3*x+1) >>> g
      steps := steps+1
      if n ≥ 19 && x ≥ start then
        cuts := cuts+1
        if j > d[n]! then exceptions := exceptions+1
        if f+d[n]!+1 < 2*n then throw <| IO.userError s!"recovery {start} at {n}"
  requireEq "recovery" (steps,cuts,exceptions) (67144178,1696165,136)

/-- Words are stored last gap first. Adding an earlier row of gain d
changes the minimum nonempty prefix to d + min(0, old minimum). -/
structure Scores where
  total : Int
  least : Int
  misses : Nat
  first : Nat
  bits : Nat
  pending : Nat
  pendingGain : Int
  deriving Inhabited

def evaluate (w : List Nat) (k a b c y h : Nat) : Scores := Id.run do
  let mut x := y
  let mut bits := h
  let mut q : Int := 0
  let mut low : Int := 0
  let mut misses := 0
  let mut pending := 0
  let mut gain : Int := 0
  for g in w do
    bits := min k (bits+g)
    x := inv x g bits
    let f := hit x
    misses := misses+(1-f)
    let d : Int := (c:Int)-a*g-b*f
    q := d+q
    low := d+min 0 low
    if bits < k then
      pending := pending+1
      gain := q
  return ⟨q,low,misses,x,bits,pending,gain⟩

def ending (w : List Nat) (p : Nat) : Nat := Id.run do
  let mut phase := p
  let mut n := 0
  for g in w do
    phase := prev phase
    if g != expected phase then break
    n := n+1
  return n

/-- Count all visited nodes, failing immediately if any empty
earlier part meets the residual demand. No intermediate slope test. -/
def fill (x h cap need : Nat) : Nat → IO Nat
  | 0 => do
    if need == 0 then throw <| IO.userError s!"surviving earlier part at {x}"
    return 1
  | r+1 => do
    if need > min (r+1) (cap+4) then return 1
    let mut nodes := 1
    for g in [1:cap+2] do
      let bits := min 49 (h+g)
      let z := inv x g bits
      nodes := nodes + (← fill z bits (cap+1-g) (need-(1-hit z)) r)
    return nodes

def joins (w : List Nat) (s : Scores) (len : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let mut choices := #[]
  let excess := w.sum-len
  for n in [max 19 len:124] do
    let e := (3^n:Nat).log2-n
    if e < excess || 4*s.total ≤ 68+3*(n:Int) then continue
    let cap := e-excess
    let before := min (n-len) (min (cap+4) ((7*cap+n-len)/10))
    if s.misses+before ≥ e+2 then choices := choices.push (n-len,cap,e+2,before)
  if choices.isEmpty then return (0,0,0,0)
  let mut tails := #[1]
  let mut tests := 0
  let mut joined := 0
  let mut nodes := 0
  for h in [1:27] do
    let mut more := #[]
    for y in tails do
      tests := tests+1
      let t := evaluate w 49 7 10 16 y h
      if t.least ≤ 0 then continue
      for (r,cap,target,before) in choices do
        if t.misses+before < target then continue
        if h < 26 then
          more := (more.push y).push (y+2^h)
          break
        joined := joined+1
        nodes := nodes + (← fill t.first t.bits cap (target-t.misses) r)
    tails := more
  return (1,tests,joined,nodes)

def refinement (w : List Nat) : IO Nat := do
  let mut tails := #[1]
  for h in [2:50] do
    let mut more := #[]
    for x in tails do
      for y in #[x,x+2^(h-1)] do
        let s := evaluate w 49 1 1 2 y h
        if s.least > 0 && s.total ≥ 5 then more := more.push y
    if more.isEmpty then return h
    tails := more
  throw <| IO.userError s!"unresolved positive list {w.reverse}"

def prefixes (weighted : Bool) : IO Unit := do
  let (a,b,c) := if weighted then (7,10,16) else (1,1,2)
  let mut live : Array (List Nat × Nat) := #[([],0)]
  let mut total := 0
  let mut peak := 0
  let mut best := 0
  let mut ends := #[0,0,0,0]
  let mut refined := 0
  let mut depth := 0
  let mut tests := 0
  let mut joined := 0
  let mut nodes := 0
  for len in [1:if weighted then 89 else 92] do
    let mut more := #[]
    for (old,q) in live do
      for g in [1:(q+c-1)/a+1] do
        let w := g::old
        if weighted && len ≥ 42 && [0,1,2,3].any (fun p => ending w p ≥ 42) then continue
        let s := evaluate w 49 a b c 1 1
        if s.least ≤ 0 then continue
        let score := s.total.toNat
        more := more.push (w,score)
        best := max best score
        if weighted then
          if 4*score ≤ 68+3*max 19 len || ending w 0 ≥ 12 then continue
          let (r,t,j,m) ← joins w s len
          refined := refined+r
          tests := tests+t
          joined := joined+j
          nodes := nodes+m
        else
          if len ≤ 90 && score ≥ 2 then
            for p in [:4] do ends := ends.modify p (max (ending w p))
          if g == 1 && score ≥ 5 then
            refined := refined+1
            depth := max depth (← refinement w)
          if len == 91 && w.reverse.take 14 != 1::List.replicate 13 2 then
            throw <| IO.userError "unexpected opening"
    live := more
    total := total+live.size
    peak := max peak live.size
  if weighted then
    requireEq "weight" (total,peak,live.size,best,refined) (111430,3005,0,110,2516)
    requireEq "joins" (tests,joined,nodes) (39546,2587,6731425)
  else
    requireEq "ordinary" (total,peak,live.size,refined,depth,ends) (7353,337,7,89,24,#[9,9,10,11])

/-- At the higher width, verify each periodic residue by traversing
the word backwards. Each tour fixes at least one further bit.
Equality at the end verifies the entire cycle modulo 2^k. -/
def period (word : String) (k a b c : Nat) (expand : Bool) : IO Unit := do
  let w := word.toList.map (fun d => d.toNat-'0'.toNat)
  unless !w.isEmpty && w.all (fun g => 1 ≤ g && g ≤ 3) do throw <| IO.userError word
  let m := w.length
  let j := w.sum
  unless (if expand then 3^m > 2^j else 3^m < 2^j) do throw <| IO.userError word
  if k == 48 && expand then
    let mut s := 0
    for i in [:m] do
      s := s+w[i]!
      unless 3^(i+1) > 2^s do throw <| IO.userError "bad rotation"
  let mut x := 1
  for _ in [:k/j+1] do
    for g in w.reverse do x := inv x g k
  let first := x
  let mut f := 0
  for g in w.reverse do
    x := inv x g k
    f := f+hit x
  unless x == first && a*j+b*f == c*m do throw <| IO.userError s!"cycle at {k}"
  if k == 48 && expand then requireEq "expanding period" (m,j,f) (148,168,127)

/-- Discard a row only after all k bits are fixed. Reusing the same
pending suffix cannot change its contribution to the upper score. -/
def closure (k a b c : Nat) : IO (Nat × Nat × Nat) := do
  let mut best : Std.HashMap (List Nat) (Nat × Int) := Std.HashMap.emptyWithCapacity.insert [] (0,0)
  let mut live : Array (List Nat) := #[[]]
  let mut bound := 0
  for r in [1:1001] do
    let mut more := #[]
    for old in live do
      let (q,known) := best[old]!
      for g in [1:(q+c-1)/a+1] do
        let w := g::old
        let s := evaluate w k a b c 1 1
        if known+s.least ≤ 0 then continue
        let score := (known+s.total).toNat
        let permanent := known+s.total-s.pendingGain
        let pending := w.take s.pending
        bound := max bound score
        if let some (q',fixed) := best[pending]? then
          unless (q':Int)-fixed == s.pendingGain do throw <| IO.userError "pending contribution"
          if q' ≥ score then continue
        best := best.insert pending (score,permanent)
        more := more.push pending
    if more.isEmpty then return (bound,best.size,r)
    live := more
  throw <| IO.userError s!"no closure at {k}"

def widths : IO Unit := do
  let mut next := 6
  for line in (include_str "periods.tsv").trimAscii.toString.splitOn "\n" do
    let [lo,hi,a,b,c,left,right,bound,states,rounds] := line.splitOn "\t"
      | throw <| IO.userError line
    let k := lo.toNat!
    let h := hi.toNat!
    let (a,b,c) := (a.toNat!,b.toNat!,c.toNat!)
    unless k == next && k ≤ h && h ≤ 48 && a > 0 && b > 0 && c > 0 do
      throw <| IO.userError line
    next := h+1
    if k == 48 then requireEq "last coefficients" (a,b,c) (127,128,254)
    period left h a b c true
    period right h a b c false
    requireEq s!"width {k}" (← closure k a b c) (bound.toNat!,states.toNat!,rounds.toNat!)
  requireEq "last width" (next-1) 48

/-- Lift a terminal word one gap at a time, then take the first
representative divisible by three. -/
def start (w : List Nat) (z : Nat) : Nat := Id.run do
  let mut h := 49
  let mut x := z
  for g in w.reverse do
    h := h+g
    x := inv x g h
  let m := 2^h
  return if x%3 == 0 then x else if (x+m)%3 == 0 then x+m else x+2*m

/-- Return the measured endpoint, halving sum and both hit counts. -/
def walk (b n : Nat) (strict : Bool) : IO (Nat × Nat × Nat × Nat) := do
  let mut x := b
  let mut j := 0
  let mut lo := 0
  let mut hi := 0
  let mut seen : Std.HashSet Nat := {}
  for _ in [:n] do
    if x ≤ 1 || x%2 != 1 || seen.contains x then throw <| IO.userError "invalid example"
    seen := seen.insert x
    lo := lo+hit (x%2^48)
    hi := hi+hit (x%2^49)
    let g := gap x
    j := j+g
    x := (3*x+1) >>> g
    if strict && x ≤ b then throw <| IO.userError "early dip"
  return (x,j,lo,hi)

def examples : IO Unit := do
  requireEq "dip" (← walk 313 29 false) (319,46,17,17)
  let (_,j,_,f) ← walk 957515952704903067360027 14 false
  requireEq "score four" (j,f) (17,7)
  let line := (include_str "periods.tsv").trimAscii.toString.splitOn "\n"
  let word := (line.getLast!.splitOn "\t")[5]!.toList.map (fun d => d.toNat-'0'.toNat)
  let b := start (word++word++word++List.replicate 481 2) 1
  let (_,a,l,h) ← walk b 925 true
  requireEq "narrow lift" (b.log2+1,b%12,a,l,h) (1513,3,1466,382,388)
  for p in [:3] do
    let e := 801-506
    let v := (e+1-p)/2
    let insert := if (e+1-p)%2 == 1 then [1,2,1] else []
    let tail := if p == 0 then List.replicate e 2 else
      insert ++ (List.replicate v [1,2,2]).flatten ++ [1,2].take p
    let w := List.replicate (506-tail.length) 1 ++ tail
    let z := #[5,37,29][p]!
    let some r := (List.range 5).find? fun i => (z+i*2^49)%5 == 0
      | throw <| IO.userError "terminal residue"
    let x := start w ((z+r*2^49)/5)
    let (endpt,total,_,hits) ← walk x 506 true
    let mut y := endpt
    let mut delay := 0
    for _ in [:10] do
      y := (3*y+1) >>> gap y
      delay := delay+1
      if y < x then break
    if y ≥ x then throw <| IO.userError "no fall"
    requireEq s!"length 506, phase {p}" (total,hits,delay) (801,210,#[3,5,10][p]!)

end Replay

def main : IO Unit := do
  Replay.examples
  Replay.prefixes false
  Replay.prefixes true
  for p in [:3] do Replay.endings p
  for p in [:4] do Replay.exits p
  Replay.recovery
  Replay.widths
