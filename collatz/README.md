# Collatz

[Related research across the Collatz problem](RELATED.md) · [Preprints and releases](../README.md#collatz)

## Uniform growth of pruned inverse trees

How fast does a backward tree grow if we can choose a different root at each depth?
For Applegate–Lagarias Conjecture C, even the smallest and largest trees have the same exponential growth rate.

Use the map $T(x)=x/2$ for even integers and $T(x)=(3x+1)/2$ for odd integers.
At depth $k$ count the integers $x$ with $T^k(x)=a$ whose entire path, including both endpoints,
avoids multiples of three. A return counts again at its new depth.
For example, at depth two both 1 and 4 reach 1, although only 4 reaches it for the first time.

Write $N_k^*(a)$ for this leaf count in the pruned $3x+1$ tree.
Let $N^-(k)$ and $N^+(k)$ be its minimum and maximum over all signed integer roots $a$
with $3\nmid a$. The [formal proof](formal/) establishes

$$
\lim_{k\to\infty}N^-(k)^{1/k}=\lim_{k\to\infty}N^+(k)^{1/k}=\frac43.
$$

This determines the exponential rate. The stronger constant-factor
estimate was proved by [singletaps](https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime).
Convergence of all positive forward orbits remains open.

The counting convention follows Applegate and Lagarias,
[*On the Distribution of 3x+1 Trees*](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=7),
§2, equations (5)–(7) and Conjecture C on page 7.

[Preprint · all versions](https://doi.org/10.5281/zenodo.25601108) · [v1.1.1](https://doi.org/10.5281/zenodo.25610570) · [Proof overview](conjecture-c/) · [Lean statements](formal/Collatz/TreeStatement.lean) · [Verification guide](conjecture-c/verification/)

## Exact-depth asymptotics and parity statistics

What happens to the leaf count after we divide out its exponential growth?
For almost every 3-adic unit root $a$, the ratio $N_k^*(a)/(4/3)^k$ tends
to a positive limit as $k$ runs through all depths.

The weight of a leaf counts the odd steps on its path to the root. For almost
every such root, the weight distribution of a uniformly chosen leaf approaches
$\mathrm{Bin}(k,1/4)$ in total variation with error $O_a(k^{-u})$ for each $0<u<1/25$.
The result on parity patterns has a
different scope. For every eligible root, all but an exponentially small
fraction of leaves have the expected pattern frequencies to within any fixed
tolerance on every interval occupying a fixed positive fraction of the path.

[Preprint · all versions](https://doi.org/10.5281/zenodo.25610712) · [v1.1.0](https://doi.org/10.5281/zenodo.25613290) · [Proof overview](exact-depth/) · [Lean statements](formal/Collatz/ExactDepth.lean) · [Verification guide](exact-depth/README.md#verify-the-supplement)

## Critical parity statistics in weighted trees

At weight $3/2$ each odd move multiplies the mass of a path by $3/2$.
For any finite collection of words, frequencies outside a fixed neighbourhood
of the segment joining Bernoulli bits of bias $1/3$ to the all-ones sequence
are exponentially unlikely, uniformly over roots and all long intervals.
At $-1$ every point of the segment is attainable on whole paths without
exponential loss. At Haar-almost every unit root only the Bernoulli endpoint
survives at this scale.

[Preprint · all versions](https://doi.org/10.5281/zenodo.25614404) · [v1.0.0](https://doi.org/10.5281/zenodo.25614405) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/critical-patterns-v1.0.0) · [Proof overview](critical-patterns/) · [Verification guide](critical-patterns/README.md#verify-the-supplement) · [Lean statements](formal/Collatz/CriticalPressure.lean)

## Uniform exact-depth limits and sharp parity laws

The normalized count $(3/4)^k N_k^*(a)$ converges uniformly over all
integer roots prime to three, including 1. Its limit is a positive
continuous function of the ternary digits of the root. The extrema
of this function give the limits of both the normalized level extrema
and the extrema of the class means of Applegate and Lagarias.

With equal leaf weights, the first correction to the binomial law
depends on the root. The error of the uncorrected law in total
variation has sharp uniform order $1/\sqrt{k}$. The running count
from the root can also be coupled to sums of independent trials with
a tail bound that controls every fixed positive moment of the maximum
discrepancy uniformly in the depth and the root.

This proof imports the Lean 4.36 development of singletaps in the
[separate package](marked/). The earlier papers keep their own toolchain.

[Preprint · all versions](https://doi.org/10.5281/zenodo.25619199) · [v1.0.0](https://doi.org/10.5281/zenodo.25619200) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/uniform-limits-v1.0.0) · [Preprint and companions](uniform-limits/) · [Lean statements](marked/Profile.lean) · [Verification guide](uniform-limits/verification/) · [Review guide](uniform-limits/REVIEW.md)

## Overlapping binary triples on forward excursions

The odd map divides out every factor of two after multiplying by three and adding one. On an excursion the inputs are distinct and greater than one, and every value after the start through the endpoint exceeds the start. The endpoint is excluded from the count.

Count overlapping copies of `111` in the lowest $K$ bits of each of the
$N$ odd inputs on a Collatz excursion. The minimum per input has two
different limits. For any target strictly between them, the least width
at which the minimum per input reaches or exceeds the target grows as $N^{1/2+o(1)}$. Above every fixed power
$N^{1/2+\epsilon}$ with $\epsilon>0$, the eventual minimum total has
an exact formula with twelve remainder cases.

[Preprint · all versions](https://doi.org/10.5281/zenodo.25671283) · [v1.0.0](https://doi.org/10.5281/zenodo.25671284) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/binary-triples-v1.0.0) · [Preprint and companions](binary-triples/) · [Lean proof map](triples/) · [Verification guide](binary-triples/verification/) · [Review guide](binary-triples/REVIEW.md)

## Odd inputs containing a binary triple

On the same odd map start above one and stop on first reaching one.
Measure the $N$ inputs before the endpoint. Count each time the low
$K$ bits contain at least one triple of consecutive ones, regardless of
the number of copies. Require only $x_N\ge x_0$. The exact minimum is
$\lfloor(2-\log_2 3)N\rfloor$ for every $N\ge19$ and finite $K\ge49$.
It is also attained on excursions starting at 3 modulo 12. The start
may depend on both length and width.

At equality for $N\ge500$ the path falls below its start within
1, 4, 7 or 10 additional operations, with a sharp deadline determined
by the fractional part of $N\log_2 3$. For distinct inputs the
limiting minimum fraction at width 48 is $127(2-\log_2 3)/128$.

[Preprint · all versions](https://doi.org/10.5281/zenodo.25700639) · [v1.0.0](https://doi.org/10.5281/zenodo.25700640) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/triple-hits-v1.0.0) · [Paper VI and companions](triple-hits/) · [Lean proof map](hits/) · [Verification guide](triple-hits/verification/) · [Review guide](triple-hits/REVIEW.md)

## First contact with a path from a smaller start

Here a tick sends an even input $x$ to $x/2$ and an odd input to
$(3x+1)/2$. Observe a path through its first drop below its start,
or indefinitely if it never drops below it. A meeting with a path
from a smaller positive start counts if the incoming path has used
no more odd inputs than the observed path has used so far. Its total
number of ticks is unrestricted.

We construct pairs of parity records that agree for arbitrarily many ticks and differ
only by `001` versus `010`. Every positive start realizing the first
record gives first eligible contact at the specified tick. Every
positive start realizing the second gives none through that tick.
Runs have bounded length, and after a fixed opening the heights
remain between two fixed multiples of the respective starts.
A separate explicit pair places the interchange at ticks 2,015 and 2,016.

[Preprint · all versions](https://doi.org/10.5281/zenodo.25702162) · [v1.0.0](https://doi.org/10.5281/zenodo.25702163) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/interchange-v1.0.0) · [Paper VII and companions](interchange/) · [Lean statements](interchange/verification/Interchange/Statements.lean) · [Verification guide](interchange/verification/) · [Review guide](interchange/REVIEW.md)
