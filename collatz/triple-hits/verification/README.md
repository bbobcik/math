# Lean verification and limiting rates

The [proof map](../../hits/) separates the theorems verified by the Lean
kernel from the finite searches and the remaining mathematical arguments.

## Run all checks

From the repository root, with the pinned Lean toolchain installed, run

```sh
collatz/triple-hits/verification/verify.sh
```

Use `--build-only` for the routine checks, including all theorem proofs,
the executable searches and comparison of regenerated Lean files. The
default run also replays the local proof terms. Manual CI additionally
replays the imports of `Hits.Separation` from an empty environment.

The package reads three source modules from [Paper V](../../triples/).
The [manifest](../../hits/lake-manifest.json) pins the Matveev library and
mathlib for Lean 4.37.1. The separate `leanchecker` command rechecks
the local compiled proof terms against their imports.
A clean checkout can populate the mathlib cache with `lake exe cache get`.
The [consumer](../../hits/Check.lean) imports the public library and prints
the theorem types and transitive axiom dependencies. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Inspect the hypotheses of
each implication along with those dependencies. The consumer fails on
any unexpected transitive axiom in a local declaration.

[Statements.lean](Statements.lean) gives a second formulation of the
two results. In particular, `PaperVI.F` takes the cardinality of a set
of *indices*. Its predicate asks for three adjacent set bits starting
at a position $j$ with $j+3\le K$. The equality `count_inputs` proves
that this count agrees with the mask implementation at every width
and length. The consumer expands the floor expressions and the path
conditions. It defines the deadline directly from the fractional part of $dN$
and checks all four open intervals. The two cutoff statements use this
same count. A single path witnesses failure for all widths through 48.
The sharpness statement specifies an arbitrary lower
bound on the start after $N$ and $K$.

## How the kernel checks the main results

The two proofs in [Results](../../hits/Hits/Results.lean) share
[`Joint.checked`](../../hits/Hits/Joint.lean). The finite computations
are split across modules. Both the build and the kernel replay can take
considerable time and memory. Reducing the thread count limits the number
of simultaneous reductions. Lake can reuse completed modules after
interruption.

The positive-prefix test stores gaps in reverse order. A value of zero
from [`scan`](../../hits/Hits/Scan.lean) means that some nonempty prefix
has nonpositive upper score. Otherwise the value is one plus the upper
score. [`Word.bound`](../../hits/Hits/Words.lean) proves coverage for
either weight. [`attach_reject`](../../hits/Hits/Attach.lean) shows
why an earlier part cannot be lost when both the division and hit
budgets are upper bounds. The kernel can omit branches that already
violate the bound of four at the preceding cut.

The generated [score proof](../../hits/Hits/QCheck.lean) and
[weight and join proofs](../../hits/Hits/Joint/) are source files.
[Generate](../../hits/Generate.lean), [GenerateJoint](../../hits/GenerateJoint.lean)
and [GenerateShort](../../hits/GenerateShort.lean) choose subdivisions
for the kernel. The last two run in that order. A normal build uses
the supplied subdivisions directly. The proofs of the branches and
the way they are joined are checked in Lean. No generator is trusted
to establish a mathematical fact.

### Accumulated additions

The [formal correction argument](../../hits/Hits/Estimates.lean)
measures the correction in natural logarithms. Write
$E_j=\log x_j+S_j\log 2-j\log 3$. Its increment is between zero
and $1/(3x_j)$. Before the first visit below 18,000, start a new
interval at each loss of at least five from the previous starting
score. On the part preceding such a loss, any two cuts have score
difference at least $-8$ in forward order. The weight bound on a
block of 320 steps without a match then gives at most 490 divisions.
Thus inputs at least double over each such block.

A complete departure would already cost five from the starting score.
Consequently after the first match we may use the prescribed gaps
up to ten steps from the end of the interval. Any 64 such steps
require at least 106 divisions. The inputs at least double when
read backwards in blocks of 64. Comparing terms a block apart in
[Geometric](../../hits/Hits/Geometric.lean) gives
$54000(E_b-E_a)\le 640+128+10$ before a loss.
[High](../../hits/Hits/High.lean) joins the intervals to give
$24(E_b-E_a)\le (5+Q_a-Q_b)\log 2$.

From the first visit below 18,000,
[SmallTail](../../hits/Hits/SmallTail.lean) bounds the remaining
multiplicative correction by $7/5$, whose square is less than two.
The remaining suffix scores at most four. The endpoint comparison
and a hit count at most the proposed minimum now force $Q_N\ge0$.
This argument permits repeated values.

### The short paths

For lengths 19 through 163 the proof divides at the **endpoint**.
If $x_N\le3077$, then $x_0\le3077$. The kernel checks all 1,538 odd
starts from 3 through 3,077, testing each qualifying cut before first
arrival at one. If $x_N>3077$, the calculation after a visit below
18,000 gives the sharper factor $10045/10000$.
[ShortBudget](../../hits/Hits/ShortBudget.lean) combines it with the
factor at most $54001/54000$ per preceding step and proves the
division budget by integer powers. The checks for a match through
length 500 use [Powers](../../hits/Hits/Powers.lean) and the peak
bound following a visit below $2^{17}$.

[Peak](../../hits/Hits/Peak.lean) checks each odd start only until a
value below that start occurs, allowing individual divisions by two.
[Visit](../../hits/Hits/Visit.lean) proves by strong induction that
the bounds hold at every later cut. [Coverage](../../hits/Hits/Coverage.lean)
combines the separate checks of the tail factors and small starts.

## Reproducing the numerical tables

[RecoveryCheck.lean](../../hits/RecoveryCheck.lean) evaluates the
recovery test over the larger original range of 1,358,936 starts.
[Replay.lean](../../hits/Replay.lean) reproduces the tables, including
the results outside Theorems 1.1 and 1.2. It uses Lean natural numbers
and integers and stops at the first discrepancy. The gap lists in
[periods.tsv](../../hits/periods.tsv) are included at build time.
Neither executable supplies premises to the kernel proofs.

[Ending](../../hits/Hits/Ending.lean) refines the last input to 30 bits.
Inverting each preceding gap adds its division count to the available
precision, up to 49 bits. Projecting the survivors to 25 bits leaves
at most eight, one and one residues in the three possible phases.
[Futures](../../hits/Hits/Futures.lean) proves that they suffice for
the future gap sums. The counts at full width below come from the
separate replay.

## What to compare

| Paper | Program | Expected result |
|---|---|---|
| Appendix A, ordinary score | `prefixes false` | 7,353 lists through length 91, seven at 91. All 89 potential crossings disappear by 24 terminal bits. The longest matching ends have lengths 9, 9, 10 and 11. |
| Appendix A, weight | `prefixes true` | 111,430 nonempty lists, upper weight at most 110, empty level 88. |
| Appendix A, departures | `exits` | In the four phases 196,608, 131,072, 196,608 and 196,608 departures. The local loss reaches six by steps 8, 1, 6 and 7 respectively. |
| Appendix B, coefficient bound | `prefixes true` and `fill` | 2,516 candidate suffixes, 39,546 residue tests and 2,587 joins at 26 bits. No completion in 6,731,425 nodes. |
| Appendix B, small values | `recovery` | All 65,535 small starts reach one by step 130. Both peak bounds and every correction test pass. |
| Appendix B, recovery | `recovery` | 1,358,936 starts, 67,144,178 operations, 1,696,165 qualifying endpoints, 136 coefficient exceptions, zero count violations. |
| §6 and Appendix C | `endings` | 6,071, 112 and 146 residues. All eleven gaps from the last input are determined. The output lists multiplicities for the seven continuations. |
| Theorem C.1 and table below | `widths` and `closure` | At width 48 the bound is 717 after 186 rounds on 145,211 states. All 26 lines reach closure. |
| §§2, 6 and Appendix C | `examples` and `period` | Recovery from 313, the score-four example, the 925-step lift, first falls at 3, 5 and 10 after length 506, and both periods for every line. |

### How the calculations cover the required sets

* **Gap lists.** Appending on the right can force an old input to become a hit.
  Reconstruct each preceding residue modulo the current power of two.
  On prepending a row of gain $d$, the minimum nonempty prefix becomes
  $d+\min(0,m)$ where $m$ was the preceding minimum. An unseen hit can
  only lower a score. The last-minimum argument in Appendix A explains why
  discarding a nonpositive upper prefix is sufficient for the exclusion.
* **Earlier gaps.** After a last minimum of the weight, the discarded part
  has nonpositive total weight. This gives the third entry of (B.1).
  At a join the remaining cost is a cap. The recursive search accepts
  unused cost and never tests an intermediate slope. It tries both values
  of each additional endpoint bit before joining.
* **Departures.** Every odd residue modulo $2^{19}$ is examined in each
  phase. A gap at least as large as the known precision is charged at that
  precision. The loss must already follow before another input is needed.
  The simulator of small positive starts instead uses exact divisions and
  stops at the length bound or first arrival at one, even after earlier dips.
* **Endings.** Lift the last measured input one bit at a time from six
  through 49 bits. Reconstruct the preceding 29 inputs at each precision.
  The only required hits occur in phase 3 and are already visible at six
  bits. Asserting that every subsequent gap consumes strictly fewer bits
  than are known proves that the extra steps have been determined.
  The size estimate in §6 proves these steps exist on the stopped path.
## Limiting minima at the smaller widths

Fix $K$. Write $d=\log_2 3$. For odd starts greater than one take $N$
odd-to-odd operations, stopping on first arrival at one. Require **distinct
inputs** and $x_N\ge x_0$. Count each time before $N$ once if the low $K$
bits contain `111`. For each line of the table the finite inequality holds
on every stretch, and the limiting minimum on the indicated class is

$$
 aJ+bF_K\ge cN-s,\qquad
 \lim_{N\to\infty}\frac{\min F_K}{N}=\frac{c-ad}{b}.
$$

The limiting minimum is unchanged if all nonempty prefixes end strictly
above the start and the start is required to be $3\bmod 12$. The start can
vary with both $N$ and $K$. The number $s$ is a sufficient allowance.
There is no claim that this allowance is best possible.

For widths 1 through 5 the limiting minimum is zero. Indeed the references
$-5,-7$ alternate with gaps 1, 2. At width five their words are `11011`
and `11001`. They miss, and every nonempty prefix of the repeated gap list
has multiplier above one. Prescribing the corresponding terminal residue
in Lemma 2.1 gives positive excursions with no hits.

| Width $K$ | $a$ | $b$ | $c$ | $s$ | Limiting hits per 100 inputs, rounded |
|---:|---:|---:|---:|---:|---:|
| 6–15 | 1 | 2 | 2 | 2 | 20.752 |
| 16 | 71 | 95 | 139 | 232 | 27.861 |
| 17 | 7 | 10 | 14 | 26 | 29.053 |
| 18–19 | 29 | 37 | 57 | 89 | 29.827 |
| 20 | 3 | 4 | 6 | 10 | 31.128 |
| 21 | 16 | 21 | 32 | 58 | 31.622 |
| 22 | 10 | 13 | 20 | 37 | 31.926 |
| 23–24 | 19 | 24 | 38 | 77 | 32.857 |
| 25 | 9 | 11 | 18 | 36 | 33.958 |
| 26 | 5 | 6 | 10 | 21 | 34.586 |
| 27–28 | 31 | 36 | 62 | 139 | 35.739 |
| 29–31 | 32 | 37 | 64 | 132 | 35.895 |
| 32–33 | 8 | 9 | 16 | 37 | 36.892 |
| 34 | 41 | 45 | 82 | 207 | 37.815 |
| 35 | 32 | 35 | 64 | 141 | 37.946 |
| 36 | 34 | 37 | 68 | 153 | 38.139 |
| 37 | 15 | 16 | 30 | 69 | 38.910 |
| 38–39 | 35 | 37 | 70 | 172 | 39.260 |
| 40 | 56 | 59 | 112 | 262 | 39.393 |
| 41 | 62 | 65 | 124 | 292 | 39.588 |
| 42 | 29 | 30 | 58 | 155 | 40.120 |
| 43–44 | 65 | 67 | 130 | 359 | 40.265 |
| 45 | 37 | 38 | 74 | 211 | 40.412 |
| 46 | 40 | 41 | 80 | 232 | 40.491 |
| 47 | 56 | 57 | 112 | 344 | 40.776 |
| 48 | 127 | 128 | 254 | 717 | 41.180 |

### Lower bounds

The ten columns in [periods.tsv](../../hits/periods.tsv) are the inclusive lower
and upper widths, $a,b,c$, an expanding gap list, a contracting gap
list, $s$, the number of states and the number of rounds. Each digit of
a gap list is a single division count. The executable verifies the allowance,
state count and number of rounds for each row. Rounded percentages play
no role in the calculation.

At the lower width apply the algorithm of Appendix C with gain
$c-ag-bI_K$ and retain the longest suffix whose gap sum is at most
$K-2$. Each earlier input has all $K$ bits fixed, since the terminal
odd bit is known. A suffix together with the sum of finalized gains
determines every subsequent calculation. The visible contribution
of the suffix is the same at every occurrence of it. Thus the largest
upper total also has the largest finalized sum for that suffix. The
program checks this equality of contributions when a suffix recurs.

From an entry with upper total $A$ try each $g\ge1$ with $A+c-ag>0$.
Recompute the pending prefixes after appending the gap. A passing
transition counts towards the maximum even if its destination is
already present with a better total. Each improvement is processed
until a round gives no improvements. The empty initial entry and
every improving entry have then had their continuations considered,
or been superseded by an entry permitting at least those continuations.
The last-minimum argument proves the finite inequality. Monotonicity
of hits proves it at every width on the line. With distinct inputs
the accumulated logarithmic correction is at most the $N$th harmonic
sum. As in Theorem C.1 this gives the lower limiting bound.

### Matching upper bounds

At the upper width the two periods on a line meet $aJ+bF_K=cN$
exactly. For a list of length $m$ and division sum $j$, the affine
identity $2^j y=3^m x+C$ gives the periodic reference
$x=C/(2^j-3^m)$. The function `period` inverts the gaps
until the terminal residue has been transported by at least $K$ bits.
It verifies a full return at precision $K$ and counts the hits on that turn. The
two mean gaps $g_-,g_+$ satisfy $g_-<d<g_+$ by integer power comparisons.

Rotate each period at a minimum of the running sum of its mean gap
minus each actual gap. That sum is zero over a full turn. Thus a prefix
of length $t$ in a rotated turn has gap sum at most $t$ times the mean.
Put $\lambda=(g_+-d)/(g_+-g_-)$. For lengths $m_-,m_+$ of the two
periods and $n=N-2$, start with two gaps of one. Use
$\lceil\lambda n/m_-\rceil$ expanding turns, then as many contracting
turns as fit, filling the last fewer than $m_+$ positions with ones.
There is room for the expanding turns for all sufficiently large $N$.

The expanding turns occupy at least $\lambda n$ positions. Charging
the remaining positions at the contracting mean would therefore cost
at most $dn$ divisions after the two initial ones. On replacing each gap in
each period by the period mean, the binary logarithm of the multiplier
increases during the expanding turns and then decreases linearly during
the contracting turns. Even if the remaining positions were all charged
at the contracting mean, this logarithm would end at or above $2(d-1)>0$.
The rotation rule puts the actual logarithm at or above this comparison
at every prefix. The final
ones only increase it. Lemma 2.1 gives arbitrarily large positive starts
in the required class with distinct values.

At distance at least $K-1$ before the end of either periodic part,
inversion fixes all $K$ bits to the periodic values from the terminal odd
bit alone. Only a bounded number of inputs near joins and in the two
short runs of ones can differ, for fixed $K$. The overall mean gap
tends to $d$. Equality on the two periods gives the limiting upper
bound $(c-ad)/b$ at the upper width and hence at all smaller widths
on the same line. This proves the claimed rates.
