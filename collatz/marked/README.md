# Uniform exact-depth limits and parity laws

[Profile.lean](Profile.lean) exports the level, parity and path theorems.
For a first reading, start at [the proof map for actual leaves](#from-ternary-densities-to-actual-leaves).
The analytic input is the following estimate.

## A signed estimate with the block counts retained

For independent bits with probability $1/4$ of one, record the cumulative
number of ones at the ends of successive blocks. A signed difference of
two successive ternary densities is released in the block containing the
corresponding one. Its average is small even when each count history is
given its own sign.

[Marked.lean](Marked.lean) exports the results in `Collatz.Marked`.
The proof uses the internal estimates of
[singletaps, *Collatz inverse trees*, v2.0.0](https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime).
The [license](LICENSE-singletaps) covers the adapted portions.

### Statement

Let $b=2^{60}$, $j,l\ge0$, $t=(l+1)b$, and $x\in\mathbb Z$.
Write $M_s$ for the number of ones through position $s$ and $s_i$
for the position of the $i$th one, starting at position one. Define

$$
Y_t=\sum_{i=1}^{M_t}3^{i-1}2^{-s_i},\qquad
H_j=3^j\mathbf1_{x\equiv Y_t\pmod{3^j}},\qquad
I_{j,l}(x)=\mathbf1_{M_{lb}\le j<M_t}(H_{j+1}-H_j).
$$

All words are sampled, even those giving no integral inverse path.
The congruence uses the inverse of two modulo powers of three. In
particular $H_0=1$. The root may be zero, negative or divisible by three.

Set $V=(M_b,M_{2b},\ldots,M_t)$. The theorem `marked_estimate` gives
constants $K,c>0$ such that for every $j,l,x$ above and every real
function $Z$ on histories with $|Z|\le1$,

$$
\left|\mathbb E[Z(V)I_{j,l}(x)]\right|\le K\exp\big(-c\log^2(4+j+t)\big).
$$

The theorem `total_mass` bounds $\sum_v |\mathbb E[\mathbf1_{V=v}I_{j,l}(x)]|$
by the same expression. The proof chooses a sign separately for each
history. The order of grouping matters. In the two-bit example in
[Check.lean](Check.lean), with a single block of length two, $x=1$ and
$j=0$, the signed masses at counts 0, 1 and 2 are $0,3/16,-1/16$.
Their absolute values sum to $1/4$, while $\mathbb E|I_{0,0}(1)|=5/8$.
The example illustrates the definitions at a small block length.
The asymptotic estimate uses the specified large block length.

### Proof of the signed estimate

1. [Statement](Marked/Statement.lean) gives the finite sum for $2^tY_t$.
   `cleared_eq` and `increment_eq` match it and the stopping rule to the
   upstream recursive definitions. `increment_congr` shows why a root
   representative at precision $j+1$ suffices.
2. [Estimates](Marked/Estimates.lean) uses
   [recovery](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/GroupRecovery.lean)
   and retains the quantitative majorant constructed in
   [RawVisible](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawVisible.lean).
   The upstream [StoppedSeries](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/BridgeCounts.lean#L19-L24)
   only controls an unmarked average on one class of roots.
   Here the complement of the close event is visible from the counts,
   so the test can be restricted to it before the signed estimate.
   On the event, a pointwise bound on absolute values pays for the test.
   The comparison of logarithms includes $j=0$.
3. [Uniform](Marked/Uniform.lean) chooses all scales before the indices,
   root and test. Both estimates hold for the same event. Taking the
   smallest of three positive rates gives a single bound.
4. [Marked](Marked.lean) applies that bound to functions of the count
   vector and then to signs on arbitrary finite sets of histories.

## From ternary densities to actual leaves

Use [Profile.lean](Profile.lean) for the full import. All the claims
below are in `Collatz.Profile` or one of its subnamespaces. A tick
includes one halving even at an odd input. Each legal word at depth
$k$ receives mass $(3/4)^k$ before normalization. The probability of
a word after normalization is the reciprocal of the actual level size.

| Step | Where to read the proof |
|---|---|
| Insert the signed test before summing increments | [Block](Profile/Block.lean) telescopes to the unpruned comparison `blocks`. [Tree](Profile/Tree.lean) identifies the pruned mass with the upstream count. |
| Read an endpoint using only block totals | [Probe](Profile/Probe.lean) and [Suffix](Profile/Suffix.lean) use one success to detect pruning, then a run of ones to test a fine ternary class. [Residue](Profile/Residue.lean) averages three rotations per digit. |
| Separate the two comparisons | [Step](Profile/Step.lean) proves `one_step` for the final count. [Grid](Profile/Grid.lean) gives `grid_mass` on a whole vector of counts. The short block comes first. |
| Sum over depths | [Limit](Profile/Limit.lean) proves `uniform_profile` and `root_one`. [Cylinders](Profile/Cylinders.lean) and [Extremes](Profile/Extremes.lean) keep precision and depth separate. [Completion](Profile/Completion.lean) and [Haar](Profile/Haar.lean) give the continuous extensions and class integrals. |
| Pass between words and integers | [Atoms](Profile/Atoms.lean) tests legality at every vertex. [Forward](Profile/Forward.lean) reverses the order of the forward input bits, and proves `bin_bijection`. [Visits](Profile/Visits.lean) proves that $2^k$ first reaches 1 at depth $k$. [Cycle](Profile/Cycle.lean) reduces the first-visit histogram to an ordinary level at 4. |
| Find the signed correction | [Mean](Profile/Mean.lean) extracts the shift and proves the recursion for its numerator in `first_equation`, [Smoothing](Profile/Smoothing.lean) bounds a difference, and [Expansion](Profile/Expansion.lean) removes the low orders. [Law](Profile/Law.lean) and [Bins](Profile/Bins.lean) bound the errors, including bin $k+1$. |
| Show sharpness | [Variation](Profile/Variation.lean) identifies the peak term. [Mode](Profile/Mode.lean) estimates the peak at multiples of four and [Sharp](Profile/Sharp.lean) passes to all depths. `doubling_pair` gives the exact difference in shifts. `sharp_pairs` chooses a fixed witness for each pair $x,2x$ with $x\equiv1\pmod3$, with one depth cutoff for all pairs. |
| Go to higher orders | [Basis](Profile/Basis.lean) fixes the polynomials by their differences and trial means. [Coefficients](Profile/Coefficients.lean), [Higher](Profile/Higher.lean) and [Variance](Profile/Variance.lean) give the limiting coefficients, the two error estimates and the variance formula. |
| Couple two entire words | [Matching](Profile/Matching.lean) matches labels. [Proposal](Profile/Proposal.lean) repairs the tree marginal. [Tracking](Profile/Tracking.lean) and [Coupling](Profile/Coupling.lean) control the cost. [Table](Profile/Table.lean) and [Moments](Profile/Moments.lean) expose the resulting joint law. |
| Let the horizon grow | [Prefix](Profile/Prefix.lean), [Streams](Profile/Streams.lean) and [Windows](Profile/Windows.lean) identify a weak limit by its cylinders. [Infinite](Profile/Infinite.lean) treats all times and proves eventual agreement of block totals. |
| Prescribe a near-central total | [Interpolation](Profile/Interpolation.lean) and [Relative](Profile/Relative.lean) bound the completion probabilities. [WeightedGrid](Profile/WeightedGrid.lean) controls the reweighted histories. [Draw](Profile/Draw.lean) couples the two required draws. [ConditionalTable](Profile/ConditionalTable.lean) gives the two uniform marginals and the tail. |

The constants are independent of the integer unit and the horizon.
An expansion order or a moment order is held fixed. The proof gives
no practical numerical threshold. Earlier visits to the root are
allowed unless a first visit is explicitly required.

## Verification

This standalone package uses the upstream Lean 4.36.0 and mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It builds independently
of the Lean 4.37.1 library in [formal](../formal/). From this directory
with Git, Bash, Elan and Python 3 installed, run

```sh
../uniform-limits/verification/cache.sh
../uniform-limits/verification/verify.sh
```

[Check.lean](Check.lean) restates the signed estimate as a sum over all
binary words and counts bits directly at each block end.
[The second consumer](../uniform-limits/verification/Check.lean) restates
the conclusions using the shortcut map on integers, explicit probabilities
and literal counts of bits. The [verification guide](../uniform-limits/verification/)
also describes the finite tests, axiom audit and additional proof checkers.

For just the signed estimate, run `lake build Marked` followed by
`lake env lean -DwarningAsError=true Check.lean` and
`lake env leanchecker -v --fresh Marked`. For both libraries the replay
root is `Profile`. In Lean 4.36.0 omitting `--fresh` can select several
modules by prefix and cause a crash in import lookup. The fresh check
takes one root and replays its complete imported environment from an
empty kernel environment.
