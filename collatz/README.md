# Collatz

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

This determines the exponential rate. A uniform constant-factor estimate and convergence of
all positive forward orbits are separate questions.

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
