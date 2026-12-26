module

public import Triples.OriginData

/-!
# Verifier for the possible origins (Appendix B)

The distinguished phase has magnitude 2743. On the complement of
the supplied set, descend to a smaller unmarked value or exhibit
a closed walk of length twelve. On the set, bound the weight up to
the distinguished phase using only four measured bits. Separately
check for a prefix whose slope is less than one.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- Read the proposed membership bit for an odd magnitude. One block covers 4096 odd
numbers in a span of 8192 consecutive integers. -/
def marked (a : Nat) := (originWords (a/8192) >>> (a/2%4096))%2 == 1

/-- An explicit closed walk avoiding the chosen point. -/
def avoids (start : Nat) : Nat → Nat → Bool
  | 0, a => a == start
  | k+1, a => a != 2743 && avoids start k (neg23.next a)

/-- Zero is an unmarked absorbing state for saturated subtraction. -/
def outside (low : Nat) : Nat → Nat → Bool
  | 0, a => avoids a 12 a
  | k+1, a => a != 2743 &&
      (let b := neg23.next a
       if b < low then !marked b else outside low k b)

/-- Modulo 16, −a/23 is 9a. For odd a the two possible positions
of a triple are determined by these two tests. -/
def four (a : Nat) := (if a%8 = 7 then 1 else 0) + (if a%16 = 7 then 1 else 0)

/-- The credit is the current weight plus 245. Test before
subtracting so that natural subtraction is exact. -/
def reaches : Nat → Nat → Nat → Bool
  | 0, a, _ => a == 2743
  | k+1, a, c => a == 2743 ||
      (let u := c+3*four a
       4 ≤ u && reaches k (neg23.next a) (u-4))

/-- Compare 3^t directly with the product of the low set bits. -/
def falls : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | k+1, a, p, q =>
      let raw := 3*a-23
      let f := ((raw ^^^ (raw-1))+1)/2
      3*p < q*f || falls k (raw/f) (3*p) (q*f)

/-- Index j represents the odd magnitude 2j+1. A marked candidate must reach the cycle
with enough credit and, except for two starts, fail a prefix slope test. An unmarked
candidate needs a descent or a closed walk avoiding 2743. -/
def originTest (j : Nat) :=
  let a := 2*j+1
  !neg23.admits a ||
    (if marked a then reaches 85 a 245 && (a == 2451 || a == 2743 || falls 69 a 1 1)
     else outside a 150 a)

end Collatz.Triples.Grid
