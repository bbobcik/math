# Uniform growth of pruned 3x+1 trees

**Boleslav Bobčík** · [Zenodo · all versions · 10.5281/zenodo.25601108](https://doi.org/10.5281/zenodo.25601108) · [v1.1.1](https://doi.org/10.5281/zenodo.25610570) · [Signed release v1.1.1](https://github.com/bbobcik/math/releases/tag/conjecture-c-v1.1.1) · [Related research](../RELATED.md)

[Manuscript](paper/conjecture-c.tex) · [Illustrated synopsis](synopsis/) · [Research story](origins/) · [Lean statements](../formal/Collatz/TreeStatement.lean)

[Counting conventions](../) · [Build the paper](paper/) · [Verify the proof](verification/)

## How the two bounds meet

A root with few branches today might have many tomorrow. To control the two extremes
we need an upper estimate that no root can beat and a lower estimate that every root
can sustain. Averaging over roots would miss both difficulties.

Read a branch backwards. Give a doubling edge weight zero and an edge to an odd predecessor weight one.
The sum along a path is its leaf weight. Group each run of doublings with the odd inverse step that
ends it. Call its length a *gap*, counting the odd step itself. Once the gaps are
fixed, the unused steps at the end must be doublings. Thus the number $w_j^k(a)$ of leaves of weight
$j$ counts legal lists of $j$ gaps within $k$ steps. The total is
$N_k^*(a)=\sum_{j=0}^k w_j^k(a)$. The empty list contributes one leaf.
See [depth](../formal/Collatz/InverseTree.lean).

Write $q=\log(4/3)$ using natural logarithms. The following reduction uses two
substantive results about gap lists. The links identify their proofs.

## Upper bound

For a stationary law of gaps, let $u$ be the mean gap, $H$ its one-gap entropy
and $c$ the residual entropy rate after observing the ternary information.
Charge $q$ per step. The key inequality is $c-qu\le 0$.

1. [The maximum of this difference](../formal/Collatz/StationaryPressure.lean)
   is attained at an extreme stationary law. This step matters because the next
   estimate is only available for extreme laws.
2. [The entropy argument](../formal/Collatz/ExtremeEntropy.lean) gives
   $c\le\max(0,H-\log 3)$. If the residual rate is positive, the ternary
   observations have entropy rate $\log 3$ per gap. The joint rate is at most $H$.
3. At mean $u>1$, the geometric entropy bound and its
   [tangent at four](../formal/Collatz/GapEntropy.lean) give $H\le qu+\log 3$.
   At $u=1$ the only gap is one and its entropy is zero.
   Thus even the maximizing law has $c\le qu$.

Fix integers $1\le j\le b$. If at arbitrarily large scales $n$ some root had
more than $\exp((qb+1)n)$ lists of $jn$ gaps costing at most $bn$ steps,
[finite transfer](../formal/Collatz/BlockRates.lean) would give a stationary law with

$$
u\le b/j,\qquad c\ge(qb+1)/j>qu.
$$

This contradiction works even if the root changes with $n$.
[Growth.totalUpper](../formal/Collatz/Growth.lean) rounds to finitely many
ratios for each tolerance and absorbs the $k+1$ possible gap counts.
The extra $n$ in the exponent costs only $1/b$ per step, with $b$ chosen arbitrarily large.

## Lower bound

For any $\delta>0$, [flexible](../formal/Collatz/ConjectureCProof.lean) supplies
common integers $r>0,K,B$ such that every root admits at least $B$ distinct lists
of $r$ gaps within $K$ steps, with

$$
K\le(4+\delta)r,\qquad \log B\ge(4q-\delta)r.
$$

The uniformity comes from [controlling visits](../formal/Collatz/UniformRule.lean)
to roots with few choices. [FlexibleMenus](../formal/Collatz/FlexibleMenus.lean)
accounts for the extra time and lost choices at these exceptional visits.
A typical-root estimate alone would leave the minimum unresolved.

Since $B>0$, some list fits and $K\ge r$. Concatenate $\lfloor k/K\rfloor$
blocks, choosing a new list at each terminal root. Equal list lengths make the
boundaries recoverable. Pad only at the end. [Repetition](../formal/Collatz/GapBlocks.lean)
therefore gives at least $B^{\lfloor k/K\rfloor}$ leaves.

For $0<\delta<4q$ this gives a lower logarithmic rate of at least
$(4q-\delta)/(4+\delta)$, tending to $q$. In Lean, `directLower` sets
$\delta=\varepsilon/4$. Since $q\le1$ and $r\le K$, the loss
$qK-\log B$ is at most $(q+1)\delta r\le\varepsilon K/2$.
The remaining half of the tolerance covers rounding down to whole blocks.

Together these estimates give the same logarithmic rate $q$ uniformly over all
roots. [Exponentiation](../formal/Collatz/TreeExtremes.lean) gives both limits.

## Reproduce the checks

Run `collatz/conjecture-c/verification/verify.sh` from the repository root.
See [verification](verification/) for prerequisites, test ranges and expected results.
