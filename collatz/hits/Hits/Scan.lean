module

public import Hits.Ending

/-! # Positive prefixes at a fixed terminal precision

Gap lists are stored with the last gap first. Zero denotes a
nonpositive prefix. A surviving list returns one plus its score.
The empty list therefore returns one. -/

@[expose] public section
namespace Collatz.Hits

def scan (a b c x h : ℕ) : List ℕ → ℕ
  | [] => 1
  | g::w =>
    let k := min 49 (h+g)
    let y := backWord x g k
    let r := scan a b c y k w
    if r = 0 then 0 else
    let s := r+c-(a*g+b*indicator y k)
    if s ≤ 1 then 0 else s

def aligns (p : ℕ) (w : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => match w with
    | [] => false
    | g::r => g == gapOf (prior p) && aligns (prior p) r n

def matchesEnd (w : List ℕ) (n : ℕ) :=
  aligns 0 w n || aligns 1 w n || aligns 2 w n || aligns 3 w n

def checkFive (x h : ℕ) (w : List ℕ) : ℕ → Bool
  | 0 => decide (scan 1 1 2 x h w ≤ 5)
  | n+1 => decide (scan 1 1 2 x h w ≤ 5) ||
    (checkFive x (h+1) w n && checkFive (x+2^h) (h+1) w n)

def allGaps (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && allGaps f n

def qTree (w : List ℕ) : ℕ → Bool
  | 0 => false
  | n+1 =>
    let r := scan 1 1 2 1 1 w
    r == 0 || ( (r ≤ 2 || !(matchesEnd w 12)) &&
      (r ≤ 5 || checkFive 1 1 w 23) &&
      ((w.length == 14 && aligns 0 w 13) || allGaps (fun g => qTree (g::w) n) r))

def rTree (w : List ℕ) : ℕ → Bool
  | 0 => false
  | n+1 =>
    let r := scan 7 10 16 1 1 w
    r == 0 || matchesEnd w 42 ||
      (r ≤ 111 && allGaps (fun g => rTree (g::w) n) ((r+14)/7))

end Collatz.Hits
