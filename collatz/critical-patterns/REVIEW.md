# Review guide for Critical parity statistics in weighted pruned 3x+1 trees

Start with [Theorems 1.1 and 1.2](paper/introduction.tex).
The [build and verification instructions](README.md) cover the paper, both
companions, the Lean supplement and a separate enumeration.

## What does the critical theorem add?

At weight $3/2$, the segment describes joint frequencies for any
fixed finite collection of words. One coefficient must work for all words
on the same interval. Exclusion holds uniformly over roots on all intervals
of length at least $\delta k$. At $-1$ every point of the segment is attained on whole paths at
this exponential scale. The positive representative $3^{k+1}-1$ has
the same legal words through depth $k$. The $k$-th root limit of one permits the probability of a
neighbourhood to tend to zero. At Haar-almost every unit, §5.3 gives exponential
exclusion away from the single Bernoulli endpoint.

The distinction matters already for the words 1 and 11. At an odd
fraction of $2/3$, the segment predicts $5/9$ adjacent ones. Independent
bits with that bias would give $4/9$. A growth estimate by odd count
alone cannot distinguish them.

## Closest comparisons checked on 24 December 2026

- [u/lyapunov_weaver, rStation post 98](https://rstation.ai/r/collatz/posts/98#comment-DIdqbgRxbx9W5akn),
  [attachment revision 9](https://rstation.ai/api/v1/comments/DIdqbgRxbx9W5akn/attachment?revision=9),
  `supplement/delayed_passage/README.md`, §B (1)–(4).
  The same text appears in revision 11. Assuming Garcia-Labiad's tilted
  estimates, (1) gives the maximum weighted growth base for the full
  shortcut tree. Its upper bound passes to the pruned tree by inclusion.
  The mean and the all-odd path give the matching lower bound for the
  maximum in §3. In (4), for odd fractions $p\ge1/3$, weighting adds
  $p\log_2(3/2)$ to $(1-p)\log_2(3/2)$. The resulting exponent is flat.
  The maximizing root can depend on the count. Compare the prefix
  construction there with §5.2. The proof of Garcia-Labiad’s Corollary 9.1
  already uses a uniform suffix count. Here the odd prefix fixes $-1$
  and the suffix must realize a whole vector of word frequencies.
- Garcia-Labiad, [Growth, v2](https://doi.org/10.5281/zenodo.25461863),
  Theorem 1.5, and [Exact totals, v1](https://doi.org/10.5281/zenodo.25466522),
  §9 and Theorem 5.1. The maximum atom bound gives the upper estimate.
  The lower estimate at every root uses a prescribed final class.
  Check the change of variables from $m$ gaps of total $k$ and the
  choice of an odd representative modulo $3^{m+1}$ with endpoint
  $1\bmod 6$. A final multiple of three would invalidate the path.
- [Skryl, chapter 75, Theorems 1–2](https://github.com/skryl/collatz/blob/6f250a4/reports/CollatzCollectedProofs.pdf)
  fixes the number of odd moves and varies the cost in ticks.
  [Garcia-Labiad, Quantitative limit laws, v1](https://doi.org/10.5281/zenodo.25507978),
  Theorems 1.1–1.2, treats almost every root and terminal statistics.
  Check whether these or other results give a shorter argument for the
  joint statement at fixed tick depth.
- [Paper I, v1.1.1](https://doi.org/10.5281/zenodo.25610570), Theorem 5.1,
  supplies the residual entropy identity for extreme laws.
  [Paper II, v1.1.0](https://doi.org/10.5281/zenodo.25613290), Theorem 1.3,
  is the unweighted case for a single word. Appendix C.1 treats the
  geometric equality case and C.2 supplies the cyclic estimate.
  The [weighted Lean implication](https://github.com/bbobcik/math/blob/exact-depth-v1.1.0/collatz/formal/Collatz/ParityPatterns.lean)
  requires a uniform lower bound and a tilt strictly below $3/2$.
  The improved convergence rates in Paper II are unused here.

## Questions for independent review

1. In [§4](paper/equality.tex), does the cyclic argument still work when
   the limiting odd fraction is one? Check the wrapping windows, possible
   loss of mean in the limit and the passage from extreme laws to one
   common mixture coefficient for every cylinder.
2. Check the conversion from sampling gaps to sampling ticks. In particular,
   account for the final run of doublings, the last anchors and all-zero
   words. Does the conversion give the same coefficient for all word lengths?
3. In [§5](paper/patterns.tex), can selecting one frequency cell and then
   one odd count hide cancellation? Check uniformity in the starting label
   when inserting an exceptional interval. In the converse direction,
   check the two endpoints and the order of the depth and weight limits.
4. In §5.3 check that averaging precedes normalization and that the
   concentration argument handles overlapping starts. In §8.1 check
   the two distinct hypotheses at $-2$ and the random suffix length.
5. Look for an earlier proof of any part of Theorem 1.1 and for any
   stronger implication of the cited results. This comparison is selective
   and establishes no priority claim.

The [Lean proof](../formal/Collatz/CriticalPressure.lean) covers the critical
stationary equality argument and its cylinder consequences. The finite-path
reduction, arbitrary word frequencies, interval bounds and attainment
are written arguments in the paper.
