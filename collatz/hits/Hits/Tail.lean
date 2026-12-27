module

public import Hits.Recovery

/-! # The multiplicative correction after the first small visit

At a cut with value x the correction factor is x*u/v. The loop
strips factors of two individually, so the ratio is unchanged
between the odd part and the raw numerator. -/

@[expose] public section
namespace Collatz.Hits

def tailOK (x u v : ℕ) : Bool :=
  x*u*5 ≤ v*7 && (x ≤ 3077 || x*u*10000 ≤ v*10045)

def tailTest : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, x, u, v =>
    if x%2 = 0 then tailTest k (x/2) (2*u) v
    else if x = 1 then true
    else tailOK x u v && tailTest k ((3*x+1)/2) (2*u) (3*v)

def tails (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => tailTest 400 (2*(a+k)+3) 1 (2*(a+k)+3) && tails a k

def Covered (a n : ℕ) := ∀ j, a ≤ j → j < a+n → tailTest 400 (2*j+3) 1 (2*j+3) = true

theorem cover {a n : ℕ} (h : tails a n = true) : Covered a n := by
  intro j l r
  induction n with
  | zero => omega
  | succ k ih =>
    rw [tails,Bool.and_eq_true] at h
    rcases lt_or_ge j (a+k) with lt|ge
    · exact ih h.2 lt
    rw [show j = a+k by omega]
    exact h.1

theorem merge {a n m : ℕ} (h : Covered a n) (i : Covered (a+n) m) : Covered a (n+m) := by
  intro j l r
  rcases lt_or_ge j (a+n) with lt|ge
  · exact h j l lt
  exact i j ge (by omega)

end Collatz.Hits
