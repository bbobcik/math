module

public import Hits.Branches

/-! # Joint test of the weight and the coefficient bound

In the reverse search the two budgets are the remaining excess
divisions and the remaining hits. Every earlier prefix has score
at most four, so the sum of its budgets must cover its length
minus four. -/

@[expose] public section
namespace Collatz.Hits

def attach (x h e f : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 =>
    r+1 > e+f+4 || allGaps (fun g =>
      let k := min 49 (h+g)
      let y := backWord x g k
      let z := indicator y k
      z > f || attach y k (e+1-g) (f-z) r) (min (e+1) (e+f+5-r))

def origin (x h : ℕ) : List ℕ → ℕ × ℕ
  | [] => (x,h)
  | g::w =>
    let k := min 49 (h+g)
    origin (backWord x g k) k w

def checkLength (n wlen sum r : ℕ) (go : ℕ → ℕ → ℕ → Bool) : Bool :=
  let j := (3^n:ℕ).log2
  let a := n-wlen
  let u := (16*wlen+1-(r+7*sum))/10
  (4*n+r < 3*j+21 || j < a+sum || 2*n < j+2+u || 2*a > j-sum+4+(2*n-j-2-u)) ||
    go a (j-sum-a) (2*n-j-2-u)

def refinement (w : List ℕ) (x h : ℕ) : ℕ → Bool
  | 0 =>
    let r := scan 7 10 16 x h w
    let y := origin x h w
    let m := max 19 w.length
    r == 0 || (List.range (min 124 ((4*r-69)/3)-m)).all fun i =>
      checkLength (m+i) w.length w.sum r (fun a e f => attach y.1 y.2 e f a)
  | k+1 =>
    let r := scan 7 10 16 x h w
    let m := max 19 w.length
    r == 0 || ((List.range (min 124 ((4*r-69)/3)-m)).all fun i =>
      checkLength (m+i) w.length w.sum r (fun _ _ _ => false)) ||
      (refinement w x (h+1) k && refinement w (x+2^h) (h+1) k)

def joinsOK (w : List ℕ) (r : ℕ) : Bool :=
  4*r ≤ 72+3*max 19 w.length || aligns 0 w 12 || refinement w 1 1 25

def joint (w : List ℕ) : ℕ → Bool
  | 0 => false
  | n+1 =>
    let r := scan 7 10 16 1 1 w
    r == 0 || matchesEnd w 42 ||
      (r ≤ 111 && joinsOK w r && allGaps (fun g => joint (g::w) n) ((r+14)/7))

theorem jointBranch {w : List ℕ} {n : ℕ} (r : ℕ)
    (bounds : scan 7 10 16 1 1 w = r ∧ r ≤ 111 ∧ joinsOK w r = true)
    (more : allGaps (fun g => joint (g::w) n) ((r+14)/7) = true) :
    joint w (n+1) = true := by
  rw [joint]
  simp only [bounds.1,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact .inr ⟨⟨bounds.2.1,bounds.2.2⟩,more⟩

end Collatz.Hits
