module

public import Triples.Sieve

/-!
# Small-numerator descent certificate (Appendix A)

The seven cases distinguish the denominator and sign. The sign of
the rational value is recorded separately from its positive odd
numerator magnitude. For each eligible candidate below the grid
cutoff, either the trajectory falls below it, or it is in a short
list for further exact examination. The list includes transients.
-/

@[expose] public section
namespace Collatz.Triples

/-- The denominator-one case with negative sign has an infinite tail
of ones, and does not occur in this finite test. -/
inductive Grid where
  | pos1 | pos5 | neg5 | pos7 | neg7 | pos23 | neg23
  deriving DecidableEq

namespace Grid

/-- Denominator after reducing a signed numerator over 805. It stays fixed along a
return in this grid. -/
def q : Grid → Nat
  | pos1 => 1
  | pos5 | neg5 => 5
  | pos7 | neg7 => 7
  | pos23 | neg23 => 23

/-- Which sign to restore when turning the positive magnitude into a numerator. -/
def negative : Grid → Bool
  | neg5 | neg7 | neg23 => true
  | _ => false

/-- The small range is [1,2^(depth+1)), with 2^depth odd inputs. -/
def depth : Grid → Nat
  | pos1 => 16
  | pos5 | neg5 | pos7 | neg7 => 18
  | pos23 | neg23 => 21

/-- A one bit at index r admits the magnitude residue r modulo q.
For q=23 the two signs use opposite doubling orbits. -/
def mask : Grid → Nat
  | pos1 => 1
  | pos5 | neg5 => 30
  | pos7 | neg7 => 126
  | pos23 => 8047776
  | neg23 => 340830

/-- Bit r of the mask permits magnitudes congruent to r modulo q. The sign is already
encoded by the choice of grid. -/
def admits (d : Grid) (a : Nat) : Bool := ((d.mask >>> (a % d.q)) % 2 == 1)

/-- The few inputs that need no descent proof. No assertion about
periodicity is made by their presence in this list. -/
def candidates : Grid → List Nat
  | pos1 => [1]
  | pos5 => [1,3,7,11,19,23,123,171,187,259,347]
  | neg5 | neg7 => []
  | pos7 => [1,5]
  | pos23 => [5,7]
  | neg23 => [2263,2359,2451,2463,2743,3091,4819]

/-- The low set bit is 2^g, since x XOR (x−1) has g+1 low ones.
The formula is used at positive x. At zero Lean division returns
zero, which also records leaving the negative branch. -/
def removeTwos (x : Nat) := x / (((x ^^^ (x-1))+1)/2)

/-- Saturated subtraction records a sign change as magnitude zero. -/
def next (d : Grid) (a : Nat) :=
  removeTwos (if d.negative then 3*a-d.q else 3*a+d.q)

/-- A positive answer witnesses an actual descent within the fuel.
Exhausting the fuel cannot certify anything. -/
def descends (d : Grid) (low : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, a => let b := d.next a; b < low || d.descends low k b

/-- Half-open enumeration over odd candidates. Most inputs descend
quickly, so the exceptional list is consulted last. -/
def test (d : Grid) (j : Nat) : Bool :=
  let a := 2*j+1
  !d.admits a || d.descends a 200 a || d.candidates.contains a

/-- Combine disjoint halves without reducing either verification
again during elaboration of the parent theorem. -/
theorem join {f : Nat → Bool} {s k : Nat}
    (l : Sieve.check f s k = true) (r : Sieve.check f (s+2^k) k = true) :
    Sieve.check f s (k+1) = true := by rw [Sieve.check,l,r]; rfl

end Grid
end Collatz.Triples
