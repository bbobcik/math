module

public import Triples.SmallCheck

/-!
# Integer verification of the graph potentials (Appendix A)

The vertex (b,i) records the phase b and the normalized magnitude
in [i/S,(i+1)/S). Read the bits of the corresponding signed residue
between the two endpoints of its bin. At most two integer words
are possible. Check every possible successor against the smaller
of the two counts. No floating-point arithmetic is used.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- S is the number of bins in one unit. Only the upper half occurs. -/
def k : Grid → Nat
  | pos1 => 18
  | pos5 | pos7 | neg23 => 15
  | neg5 | pos23 => 17
  | neg7 => 16

/-- Number S of equal bins in the unit interval before restricting to normalized
magnitudes. -/
def scale (d : Grid) := 2^d.k
/-- First occupied index. A positive integer divided by two to the power of its bit
length lies in [1/2,1). -/
def half (d : Grid) := d.scale/2
/-- Common denominator qS of the interval endpoints used to bound the leading bits of
the signed residue. -/
def modulus (d : Grid) := d.q*d.scale

/-- Largest word length with at most one unit of uncertainty. -/
def bits : Grid → Nat
  | pos1 => 18
  | pos5 | pos7 => 17
  | neg5 | neg23 => 19
  | neg7 => 18
  | pos23 => 21

/-- The order fixes the layout of the certificate. -/
def residues : Grid → List Nat
  | pos1 => [0]
  | pos5 | neg5 => [1,2,3,4]
  | pos7 | neg7 => [1,2,3,4,5,6]
  | pos23 | neg23 => [1,2,3,4,6,8,9,12,13,16,18]

/-- Three bits per entry, holding the population count on five bits. -/
def count5 (x : Nat) := (0xb238da8da6918da691691448 >>> (3*(x%32)))%8

/-- Each set bit of t denotes a distinct triple start. Twenty
positions cover the longest (22-bit) word. -/
def countWord (x : Nat) :=
  let t := x &&& (x >>> 1) &&& (x >>> 2)
  count5 t + count5 (t >>> 5) + count5 (t >>> 10) + count5 (t >>> 15)

/-- For negative values the phase is positive. Reversing the bin
subtracts one further unit at its lower end. -/
def lower (d : Grid) (b i : Nat) :=
  if d.negative then b*d.scale-i-1 else b*d.scale+i

/-- A bin of width 1/D meets at most two words at the chosen depth.
The upper endpoint is excluded for positive inputs. In a negative
bin an odd numerator cannot land on a word boundary. -/
def guaranteed (d : Grid) (b i : Nat) :=
  let l := d.lower b i
  let B := 2^d.bits
  min (countWord (l*B/d.modulus)) (countWord (((l+1)*B-1)/d.modulus))

/-- The inverse of two modulo q, applied once or twice. -/
def destination (d : Grid) (b f : Nat) :=
  let u := (d.q+1)/2
  (3*b*u*(if f == 2 then 1 else u))%d.q

/-- Integer potential stored with sign reversed. Blocks of 256
consecutive values are packed in base 2^18. -/
def potential (d : Grid) (data : Nat → Nat) (b i : Nat) :=
  let j := b*d.half+(i-d.half)
  (data (j/256) >>> (18*(j%256)))%262144

/-- Four candidate bins before the final normalization. -/
def raw (d : Grid) (i : Nat) := if d.negative then 3*i-1 else 3*i

/-- Each possible unnormalized integer determines its own factor.
It is enough to check the four integers starting at raw. -/
def successor (d : Grid) (data : Nat → Nat) (b a : Nat) :=
  let f := if a < 2*d.scale then 2 else 4
  d.potential data (d.destination b f) (a/f)

/-- Negative graphs use units of 1/1000 and a strict saving of
one unit per row. The range check is used on nonclosed paths. -/
def vertex (d : Grid) (data : Nat → Nat) (b j : Nat) : Bool :=
  let i := d.half+j
  let p := d.potential data b i
  let a := d.raw i
  let high := max (max (d.successor data b a) (d.successor data b (a+1)))
    (max (d.successor data b (a+2)) (d.successor data b (a+3)))
  let h := d.guaranteed b i
  p ≤ 250000 && (if d.negative then decide (high+4001 ≤ p+3000*h)
    else decide (high+4 ≤ p+3*h))

/-- All vertices for every admitted phase. -/
def verified (d : Grid) (data : Nat → Nat) :=
  d.residues.all (fun b => Sieve.check (d.vertex data b) 0 (d.k-1))

/-- Constant leaf and binary branch for the packed certificate. The
subtrees are closed functions so kernel reduction follows just one
branch at each comparison. -/
def leaf (n : Nat) (_ : Nat) := n

/-- Route a block number through the packed table. Equality goes right because the cut
is the first index of the right subtree. -/
def branch (cut : Nat) (left right : Nat → Nat) (j : Nat) :=
  (bif j < cut then left else right) j

end Collatz.Triples.Grid
