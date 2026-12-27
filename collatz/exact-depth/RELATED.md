# Inverse-tree literature and proof comparisons

Review updated 25 December 2026. These comparisons concern the linked
versions. They do not establish priority or certify a complete external proof.

For later results on these questions, see the [shared Collatz catalogue](../RELATED.md).
The notes here document Paper II, including the external replay and the
difference between the written and formal error bounds.

## Sources for the original comparison

| Source examined | Result and relation to this paper |
|---|---|
| Garcia-Labiad, [Growth](https://doi.org/10.5281/zenodo.24295034), [v2](https://doi.org/10.5281/zenodo.25461863) | Theorem 1.3 gives Conjecture C. Proposition 7.1 gives the first two conditions of §8. Theorem 7.2 also gives uniform convergence of the stationary cylinder densities under C′. |
| Garcia-Labiad, [Exact totals](https://doi.org/10.5281/zenodo.25466521), [v1](https://doi.org/10.5281/zenodo.25466522) | Theorems 1.1 and 8.1 concern minima and power sums at fixed gap total. In §2, to get weight $j>0$ at depth $k$, sum over final success times $j\le t\le k$, deleting the lists with $a\equiv A_j\bmod 3^{j+1}$. Each remaining list has one continuation by doubling. Weight zero contributes one leaf. The exponential rates alone do not control the sum of absolute errors in §3. |
| Garcia-Labiad, [Quantitative limit laws](https://doi.org/10.5281/zenodo.25507977), [v1](https://doi.org/10.5281/zenodo.25507978) | Theorem 1.1 gives the individual-depth limit for live shortcut trees after conversion to unit Haar probability. Its $L^2$ rate is $1/525$. Theorem 1.2 gives relative errors for terminal words and residues on logarithmic windows at almost every unit. Sections 3 and 7 here concern the full weight distribution and simultaneous pattern frequencies on long intervals. |
| singletaps, [v2.0.0, expanded statement](https://github.com/singletaps/collatz-inverse-tree-growth/blob/v2.0.0/cprime/CPrimeStatement.lean) | The first bounds in *conjecture_C_prime_expanded* give C′ on signed integer roots. The pruning equivalence covers intermediate vertices. Every depth uses finitely many residues, so the bounds pass to all ternary units. A clean build and independent local kernel replay passed. See the reproduction notes below. |

## External replay

The [singletaps v2.0.0 source archive](https://github.com/singletaps/collatz-inverse-tree-growth/archive/refs/tags/v2.0.0.zip)
was checked separately from this repository. The release pins Lean 4.36.0
and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Run the following inside its `cprime` directory.

~~~sh
python3 verify_all.py --hash-only
lake exe cache get
python3 verify_all.py --jobs 4 --check-git
~~~

All 290 local modules built from source and passed individual replays.
The audit checked 927 declarations for axioms outside the standard three.
The full imported environment passed `leanchecker -v --fresh CPrimeOriginal`.
The supplied [second target](https://github.com/singletaps/collatz-inverse-tree-growth/blob/v2.0.0/verification/IndependentTarget.lean)
also checked against the clean objects. Its conclusion uses explicit
extremal witnesses and tests divisibility at every vertex. It is an
alternate statement of the same proof.

## From C′ to the Limit Function Conjecture

The forward implication in *Growth*, Theorem 7.2, needs two identifications.
First, multiplication by $(3/4)^k$ turns the external signed-root bounds
into bounds on our $W_k$. Each finite unit class has an integer representative,
and a path returning to a label counts again at its new depth. Second,
Garcia-Labiad's $W_j$ in §7 is the density relative to uniform probability
on the unit classes at precision $j$. It equals our $P_j f$.

Here is a check of the implication, independent of the converse.
Passing to our almost-sure limit gives the two constant bounds on $f$
almost everywhere. Averaging gives those bounds on every $P_j f$.
For their upper and lower limiting envelopes $H,L$ over shrinking
cylinders and increasing depths, $H\le BH$ and $L\ge BL$, with $B$
as in §4. The odd branch is clopen and costs only one digit of precision.
At a maximum of $H/L$, with value $c$, equality holds throughout
$H\le BH\le cBL\le cL$. The positive doubling coefficient propagates
the maximum to the doubling orbit. This orbit is dense since two
generates each finite unit group. The maximizer set is closed by upper
semicontinuity, so $H=cL$ everywhere. Both are continuous, and $BH=H$.

Normalize $H$ to have integral one. Its cylinder averages satisfy
the same recursion as $P_j f$. At precision one the average on class
1 equals three quarters of that on class 2, determining both by the
normalization. At every greater precision the difference between two
solutions with the same preceding row has supremum norm at most
three quarters of itself. Thus the rows coincide. Uniform continuity
of the normalized function gives uniform convergence of the averages
to a strictly positive continuous function. This last argument is a
written proof. It makes no claim that $W_k(1)$ converges.

## The elapsed-time estimate

[Leen](https://doi.org/10.5281/zenodo.23268831), [v1, §3 and Corollary 4.1](https://doi.org/10.5281/zenodo.23268832)
uses a prefix conditioned on its own total. In *Quantitative limit laws*,
Lemma 3.1 additionally retains the tail total. Revealing both totals
determines their sum. Given the totals, the independent blocks remain
independent. Revealing the lower residues fixes the carry, and multiplying
the tail by a unit permutes each next-digit fibre. Conditional convolution
therefore gives the same contraction with the observed tail information.
The prefix entropy row is unchanged. For the discrete averaging lemma
one can fix the initial index at one, then take the row threshold large
enough to absorb the vanishing entropy loss and discretization errors.

At $c=2019/800$ and $\kappa=27/25$, the [rational check](verification/envelope.py)
bounds the integral from above by $1884291866542183/1638400000000000$.
This leaves a margin greater than $6/10000$ against $4\log(4/3)$.
Appendix A gives the observed-total argument with the convex entropy
deficit. The exact numerical check does not formalize that argument.

| Proof | Tree size | Joint error and total variation |
|---|---|---|
| Written, Appendices A.3 and B.3 | $1/25$ | $1/25$ |
| Written, Appendices A.2 and B.3 | $1/40$ | $1/40$ |
| Written, Lean digit bound and Appendix B.3 | $53/10000$ | $53/10000$ |
| Lean, unconditional | $53/10000$ | $53/10106$ |
| Lean, assuming the elapsed-time estimate in Garcia-Labiad’s Lemma 3.1 | $1/25$ | $1/27$ |

Entries are strict upper endpoints for positive exponents. The formal gap is the estimate
on the mean chi-square divergence in *Quantitative limit laws*, Lemma 3.1.
[ObservedTotal](../formal/Collatz/ObservedTotal.lean) checks its normalization.
The grid proof uses the linear entropy price $8/9$ and cannot just substitute
$27/25$ in the existing certificate. The sharper proof uses the nonlinear
envelope and a finer entropy row. The additional comparison in Appendix B.3
also needs a separate formal proof.

## Search coverage and distinctions

The original Paper II review screened 433 rStation titles and previews, DataCite
title searches on Collatz trees and tilted Syracuse measures, 22 arXiv
results for Collatz and tree, and the first 100 GitHub repositories
returned for Collatz in Lean sorted by update. These counts describe the
search results, not full-text reviews. That review found no matching joint error or uniform
long-interval theorem in the sources then checked. See the [subsequent
Plasma AI comparison](../RELATED.md#plasma-ai-and-the-four-papers).

- In *Quantitative limit laws*, equation (6) sums the marked differences
  over heights before estimating the error. Cancellation in that sum
  cannot bound the sum of absolute errors over heights. The terminal
  product law does imply short-word probabilities for live paths by
  conditioning on a nonzero terminal residue modulo three. It does not
  control a growing collection of interior windows at every root.
- [El Jaouhari](https://doi.org/10.5281/zenodo.24143727), [v1, Theorems A–C](https://doi.org/10.5281/zenodo.24143728)
  studies fixed totals around twice the gap count and predecessor budgets.
  [Winkler](https://doi.org/10.5281/zenodo.25181073), [v1.0, Theorem 1](https://doi.org/10.5281/zenodo.25181074) gives
  relative expansions for balanced sums against the Syracuse measure.
  The quarter-law comparison needs totals near four times the gap count.
- [Ali](https://doi.org/10.5281/zenodo.24605429), [v0.01, Theorem 1](https://doi.org/10.5281/zenodo.24605430) bounds
  individual primitive Fourier coefficients. This includes mean four but
  does not supply the sum over histories conditioned on the elapsed time.
  [Ibrahimi](https://doi.org/10.5281/zenodo.25128828), [v1.0, Theorem 2.1](https://doi.org/10.5281/zenodo.25128829)
  concerns first-letter decoding for a geometric ratio below
  $1-1/\log_2(3)$. The ratio here is $3/4$.
- [Skryl's research overview](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/README.md)
  distinguishes optimal attainable inverse costs from sampling leaves.
  [Explicit collision bounds](https://doi.org/10.5281/zenodo.25604082),
  [v1.1.0](https://doi.org/10.5281/zenodo.25604083), develop the C′ argument.
  This latter entry was screened at the
  [repository overview](https://github.com/aaddbda/collatz-cprime-explicit-lean)
  level only.

## Discovery queue

The [shared guide](../RELATED.md#following-the-literature) tracks new
work and revisions. Useful search phrases for Paper II include “live
shortcut counts”, “exact totals”, “conditioned Syracuse”, “leaf weights”,
“terminal parities” and “limit function”. Compare the clock, pruning rule,
root measure, error norm and quantifiers before transferring an estimate.
