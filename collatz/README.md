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

[Preprint on Zenodo](https://doi.org/10.5281/zenodo.25601108) · [Manuscript and index](conjecture-c/paper/) · [How the two bounds meet](conjecture-c/) · [Lean declarations](formal/Collatz/TreeStatement.lean)

## Exact-depth asymptotics and parity statistics

[Zenodo DOI 10.5281/zenodo.25610713](https://doi.org/10.5281/zenodo.25610713) · [Preprint and verification](exact-depth/) · [Main Lean statement](formal/Collatz/ExactDepth.lean)

For almost every ternary unit the normalized counts converge through all depths,
and leaf weights approach a binomial law. Uniform parity-pattern frequencies hold
even when the root varies with the depth.
