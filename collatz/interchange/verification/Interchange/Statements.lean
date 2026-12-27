module

public import Collatz.LeafParity
public import Mathlib.Basic.Real.Basic

/-! The two clocks, the common parities and the two statements of Paper VII.
Parity words are read chronologically. A lift specifies the entire word,
including the three bits that announce the next entrance. -/
@[expose] public section
namespace Collatz.Interchange
open Collatz
abbrev Word := List Bool
def ones (r : ℕ) : Word := List.replicate r true
def zeros (r : ℕ) : Word := List.replicate r false
def lead : Word := [false,true,true]
def crest (r : ℕ) := zeros 1 ++ ones r
def repeated (r : ℕ) (u : Word) := (List.replicate r u).flatten
def height (n t : ℕ) := tick^[t] n
def odds (n t : ℕ) := (InverseTree.forwardBits t n).count true
def realizes (n : ℕ) (w : Word) :=
  0 < n ∧ InverseTree.forwardBits w.length n = w
def many (w : Word) := ∀ b : ℕ, ∃ n, b < n ∧ realizes n w

/-- Only the original path has a stopping rule. The first strict descent
itself is observable. All examples below stay strictly above n. -/
def observed (n t : ℕ) := 1 < n ∧ ∀ i < t, n ≤ height n i
def visit (n t x s : ℕ) := 0 < x ∧ x < n ∧ height n t = height x s ∧
  odds x s ≤ odds n t
def contact (n t : ℕ) := observed n t ∧ ∃ x s, visit n t x s
def firstAt (n t : ℕ) := contact n t ∧ ∀ i < t, ¬ contact n i
def noneThrough (n t : ℕ) := ∀ i ≤ t, ¬ contact n i
def above (n t : ℕ) := 1 < n ∧ ∀ i, 0 < i → i ≤ t → n < height n i

/-- The visitor must be present. The two sides use the odd counts in
their own remaining suffixes. Cross multiplication avoids signed powers. -/
def aligned (n t x s i j : ℕ) :=
  i ≤ t ∧ j ≤ s ∧ t - i = s - j ∧
  3^(odds n t - odds n i) * (height n i + 1) =
  3^(odds x s - odds x j) * (height x j + 1)

/-- This condition quantifies over all visitors, including any
who entered from below n more than once. z is the cut after the new run. -/
def matchAndMiss (n t m z : ℕ) := ∀ x s, visit n t x s →
  (∀ i ≤ m, ¬ ∃ j, aligned n t x s i j) ∧
  (∃ j, aligned n t x s z j ∧ odds n t - odds n z < odds x s - odds x j)
/-- The suffix after the last visit below n has bounded length. -/
def recent (n t D : ℕ) := ∀ x s, visit n t x s →
  (∃ u ≤ s, height x u < n ∧ (∀ r, u < r → r ≤ s → n ≤ height x r) ∧ s - u ≤ D)

/-- An isolated one is attached to the preceding zero. A complete return
contains a maximal nonempty group of 011 blocks and a nonempty exit.
The following entrance is supplied by the next return or the lookahead. -/
def tailWord (w : Word) :=
  ∃ ps : List Word, (∀ a ∈ ps, a = [false] ∨ a = [false,true]) ∧ ps.flatten = w
def full (w : Word) := ∃ r a t, 0 < r ∧ tailWord t ∧ ones a ++ t ≠ [] ∧
  w = repeated r lead ++ ones a ++ t

/-- Bounds for all constant-bit runs, including those crossing a join.
The final three lookahead bits do not belong to this tested word. -/
def runs (w : Word) (D : ℕ) := ∀ (u v : Word) (b : Bool) (k : ℕ),
  w = u ++ List.replicate k b ++ v → k ≤ D
def higher (n i j : ℕ) := height n i < height n j
def lower (n i j : ℕ) := height n j < height n i
def closeAt (n n' i : ℕ) (ε : ℝ) :=
  |(height n i : ℝ) / n - (height n' i : ℝ) / n'| < ε
def inBand (n m t : ℕ) (H U : ℝ) :=
  ∀ i, m ≤ i → i ≤ t → H*n ≤ (height n i : ℝ) ∧ (height n i : ℝ) ≤ U*n

/-- The two schedules literally share every whole return except the
last. Here the list includes that last return on the successful side.
The endpoint is an entrance, but its group beyond the cut is unobserved. -/
def marks (n n' m : ℕ) (rs : List Word) (ε : ℝ) :=
  (∀ j ≤ rs.length, closeAt n n' (m + (rs.take j).flatten.length) ε) ∧
  ∀ j < rs.length,
    let i := m + (rs.take j).flatten.length
    let l := m + (rs.take (j+1)).flatten.length
    (higher n i l ∧ higher n' i l) ∨ (lower n i l ∧ lower n' i l)

/-- A family with a fixed pair of endings. L varies. The prescribed
list B may be empty. a gives the inserted gain and g starts the loss. -/
structure Family where
  P : ℕ
  Q : ℕ
  V : ℕ → Bool
  q : ℕ
  a : ℕ
  g : ℕ
  left : Word
  right : Word
  U : ℝ
  D : ℕ
  waits : Set ℕ

def Family.headWord (f : Family) (m L : ℕ) :=
  ones m ++ [false,true] ++ ones f.P ++ crest f.Q ++
    List.ofFn (fun i : Fin L => f.V i.val) ++ ones f.q

def endings (f : Family) :=
  2 ≤ f.P ∧ 1 ≤ f.Q ∧ 4 ≤ f.q ∧ 4 ≤ f.a ∧ 4 ≤ f.g ∧
  tailWord f.left ∧ tailWord f.right ∧
  ∃ u v : Word, f.left = u ++ [false,false,true] ++ v ∧
    f.right = u ++ [false,true,false] ++ v

/-- Per-wait conclusions. Equal counts and the initial run of the last
return are required by the displayed word forms. Strict signs use the
actual heights on each lift. -/
def goodAt (H : ℝ) (B : List Word) (m : ℕ) (f : Family) (L : ℕ) (ε : ℝ) :=
  let p := f.headWord m L
  let z := p.length
  let common := p ++ crest f.a ++ B.flatten
  let last := crest f.g ++ f.left
  let alt := crest f.g ++ f.right
  let w := common ++ last
  let w' := common ++ alt
  let t := w.length
  w'.length = t ∧ last.count true = alt.count true ∧
  many (w ++ lead) ∧ many (w' ++ lead) ∧ runs w f.D ∧ runs w' f.D ∧
  ∃ pre : List Word, p = ones m ++ pre.flatten ∧
    (∀ r ∈ pre ++ [crest f.a] ++ B ++ [last,alt], full r ∧ r.length ≤ f.D) ∧
    ∀ n n', realizes n (w ++ lead) → realizes n' (w' ++ lead) →
      n ≠ n' ∧ above n t ∧ above n' t ∧
      inBand n m t H f.U ∧ inBand n' m t H f.U ∧
      firstAt n t ∧ noneThrough n' t ∧ matchAndMiss n t m z ∧ recent n t f.D ∧
      higher n z (z+(crest f.a).length) ∧ higher n' z (z+(crest f.a).length) ∧
      lower n common.length t ∧ lower n' common.length t ∧
      marks n n' m (pre ++ [crest f.a] ++ B ++ [last]) ε

/-- The family, constants and an unbounded set of waits are fixed before
the desired tolerance. The same wait must work for every pair of lifts. -/
def interchange : Prop :=
  ∀ H : ℝ, 1 < H → ∀ B : List Word, (∀ r ∈ B, full r) →
  ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀, ∃ f : Family, endings f ∧ H < f.U ∧
    (∀ M : ℕ, ∃ L ∈ f.waits, M ≤ L) ∧
    (∀ L ∈ f.waits, ∃ ε : ℝ, 0 < ε ∧ goodAt H B m f L ε) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ L ∈ f.waits, M ≤ L → goodAt H B m f L ε

/-- Separate finite example. There is no dependence on the existence
of the word V. Its two direct visitor clocks refer to different origins. -/
def example2016 : Prop :=
  let p := ones 4 ++ repeated 90 (crest 4 ++ crest 3 ++ zeros 2)
  let c := p ++ ones 921 ++ crest 4 ++ crest 29 ++ zeros 64
  let w := c ++ [false,true]
  let w' := c ++ [true,false]
  c.length = 2014 ∧ many (w ++ lead) ∧ many (w' ++ lead) ∧
  ∀ n n', realizes n (w ++ lead) → realizes n' (w' ++ lead) →
    n ≠ n' ∧ above n 2016 ∧ above n' 2016 ∧
    odds n 2016 = 1589 ∧ odds n' 2016 = 1589 ∧
    2^502*n < height n 2016 ∧ 2^502*n' < height n' 2016 ∧
    firstAt n 2016 ∧ noneThrough n' 2016 ∧ matchAndMiss n 2016 4 1915 ∧
    let x := (height n p.length + 1)/2^12 - 1
    visit n 2016 x 1010 ∧ odds x 1010 = 955 ∧
    visit n 2016 (tick x) 1009 ∧ odds (tick x) 1009 = 954

end Collatz.Interchange
