module

public import Hits.Ending
public import Hits.Recovery

/-! # Adaptive subdivision at a departure

The cost is the gap plus the indicator. A cost of 66 over
thirty steps means a loss of six. At the first cut where this
holds no further information about the orbit is required. -/

@[expose] public section
namespace Collatz.Hits

def past (p x h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let q := prior p
    let g := gapOf q
    let k := min 49 (h+g)
    let y := backWord x g k
    g + indicator y k + past q y k n

def forward (x h c : ℕ) : ℕ → Bool
  | 0 => decide (66 ≤ c)
  | n+1 =>
    if 66 ≤ c then true else
    let a := 3*x+1
    let g := guess a
    let y := a/2^g
    let b := c+indicator x h
    if a%2^h = 0 then decide (68 ≤ b+h)
    else (g < h && a == 2^g*y && y%2 == 1 && 64 ≤ b+g) &&
      forward (y%2^(h-g)) (h-g) (b+g-2) n

def conforms (p x : ℕ) :=
  let g := gapOf p
  let a := 3*x+1
  decide (a = 2^g*(a/2^g) ∧ (a/2^g)%2 = 1)

def exitsAt (p x h : ℕ) :=
  let c := past p x h 30
  decide (63 ≤ c) && forward x h c 8

def splitExit (p x h : ℕ) : ℕ → Bool
  | 0 => exitsAt p x h
  | n+1 => exitsAt p x h || (splitExit p x (h+1) n && splitExit p (x+2^h) (h+1) n)

def exitTest (p : ℕ) := (List.range 4).all fun i =>
  conforms p (2*i+1) || splitExit p (2*i+1) 3 16

end Collatz.Hits
