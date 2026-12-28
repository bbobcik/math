# Changelog

## Unreleased

## [Interchange v1.0.0](https://github.com/bbobcik/math/releases/tag/interchange-v1.0.0) · 2026-12-28

- Added the [Paper VII preprint and companions](collatz/interchange/) on
  opposite first-contact decisions after arbitrarily long common parity
  histories with bounded runs.
- Included [Lean proofs](collatz/interchange/verification/) of the general
  theorem and a separate example at tick 2,016, with statement checks
  and a [workflow](.github/workflows/interchange.yml) for builds and kernel replay.

## [Triple hits v1.0.0](https://github.com/bbobcik/math/releases/tag/triple-hits-v1.0.0) · 2026-12-28

- Added the [Paper VI preprint and companions](collatz/triple-hits/) on
  the minimum number of inputs with a hit and the sharp descent bound
  at equality. Both uniform cutoffs are sharp.
- Added [Lean proofs](collatz/hits/) of both main theorems and both cutoff
  counterexamples, with a separate Lean replay of the finite searches.
- Included the exact limiting rate at width 48 for distinct inputs and
  the [finite calculations and smaller-width rates](collatz/triple-hits/verification/).

## [Binary triples v1.0.0](https://github.com/bbobcik/math/releases/tag/binary-triples-v1.0.0) · 2026-12-27

### The threshold exponent for overlapping binary `111`s on Collatz excursions

- Proved the threshold exponent for the minimum number of overlapping
  binary triples on excursions of the odd Collatz map.
- Determined the eventual minimum in the wide regime for all twelve
  length classes. Proved that both limiting means persist under the
  endpoint condition alone and gave counterexamples to the exact table.
- Added the [illustrated synopsis and research story](collatz/binary-triples/),
  the [Lean supplement](collatz/triples/), [reproducible finite checks](collatz/binary-triples/verification/)
  and a [guide for review](collatz/binary-triples/REVIEW.md).

## [Uniform limits v1.0.0](https://github.com/bbobcik/math/releases/tag/uniform-limits-v1.0.0) · 2026-12-25

### Uniform exact-depth limits and sharp parity laws in pruned 3x+1 trees

- Proved uniform convergence of the normalized pruned counts and the
  two Applegate–Lagarias extremal limits. At 1 the limiting proportion
  of first visitors is $7/16$ in shortcut time.
- Identified the root-dependent correction to the binomial law and its
  sharp uniform order in total variation. Coupled the running counts
  to independent trials, with extensions to infinite paths and to
  conditioning on a near-central total.
- Extended sharpness to every pair $x,2x$ with $x\equiv1\bmod3$.
  Computed signed class averages and derived a Brownian limit and
  the law of the iterated logarithm from the couplings.
- Added the [illustrated synopsis and research story](collatz/uniform-limits/),
  a [Lean 4.36 package](collatz/marked/) using singletaps’ C′ proof,
  [verification instructions](collatz/uniform-limits/verification/)
  and a [guide for review](collatz/uniform-limits/REVIEW.md).

## [Critical patterns v1.0.0](https://github.com/bbobcik/math/releases/tag/critical-patterns-v1.0.0) · 2026-12-24

### Critical parity statistics in weighted pruned 3x+1 trees

- Characterized joint parity frequencies at weight $3/2$, including
  uniform exclusion on long intervals, attainment at $-1$ and the
  almost-everywhere result for 3-adic unit roots.
- Added the [illustrated synopsis and research story](collatz/critical-patterns/),
  the Lean proof of the stationary equality case, and checks of the
  declarations, axioms and finite counts.

## [Exact-depth v1.1.0](https://github.com/bbobcik/math/releases/tag/exact-depth-v1.1.0) · 2026-12-24

### Exact-depth asymptotics and parity statistics in pruned 3x+1 trees

- Stated the written bounds for every positive exponent below $1/25$
  for normalized tree size, joint error over odd counts and almost-sure
  total variation. Theorem 4.2 gives the transfer from digit decay.
- Moved the comparison by digit into §6. Appendix B.4 gives the simpler
  cutoff proof used for the Lean rates. The Lean statements are unchanged.
- Strengthened the elementary digit estimate to $21/20$, clarified the
  attribution of the uniform bounds and added links to the cited revisions.

## [Exact-depth v1.0.0](https://github.com/bbobcik/math/releases/tag/exact-depth-v1.0.0) · 2026-12-24

### Exact-depth asymptotics and parity statistics in pruned 3x+1 trees

- Added the [preprint](collatz/exact-depth/), the illustrated synopsis
  *The odds in a Collatz tree* and the research story *How the depth
  entered the proof*. The three documents share a version independent
  of the Conjecture C releases.
- Distinguished the joint weight and pattern results from earlier limit laws.
  Lean verifies the rate transfer with Garcia-Labiad’s digit estimate
  as a hypothesis. Appendix B gives a separate written refinement.
- Improved the unconditional tree-size and joint error exponents to
  $1/189$ and $1/191$. Added the Lean proofs, statement checks, rational
  entropy certificate and finite counting tests.
- Recorded the [external C′ replay and literature comparisons](collatz/exact-depth/RELATED.md).

## [Conjecture C v1.1.1](https://github.com/bbobcik/math/releases/tag/conjecture-c-v1.1.1) · 2026-12-24

### Uniform growth of pruned 3x+1 trees

- Cited Garcia-Labiad’s proof of Conjecture C and the stronger constant-factor
  bounds formalized by singletaps. The published v1.1.0 files are unchanged.
- §1 explains why the exact-depth preimage count equals the leaf count even
  for roots on cycles. It also distinguishes the earlier bounds for every
  3-adic unit root from the almost-sure growth rate.
- §9 explains how the Lean proof sums over windows and bounds exceptional
  visits. The formal proof uses an exponential moment in place of the
  block-boundary entropy argument in §8.3. The theorem and Lean sources
  are unchanged.
- Added the [Zenodo citation](https://doi.org/10.5281/zenodo.25601109)
  for the preprint and its companions.

### Repository

- Added [licensing terms](LICENSE.md) for documents and illustrations
  (CC BY 4.0) and for code and Lean proofs (MIT).

## [Conjecture C v1.1.0](https://github.com/bbobcik/math/releases/tag/conjecture-c-v1.1.0) · 2026-12-24

Added the illustrated proof sketch *Counting backwards in Collatz trees*
and the research story *From binary digits to Conjecture C*. All three
PDFs carry the release version. The Lean sources are unchanged from v1.0.0.

## [Conjecture C v1.0.0](https://github.com/bbobcik/math/releases/tag/conjecture-c-v1.0.0) · 2026-12-24

First signed release of *Uniform growth of pruned 3x+1 trees*, with
the Lean proof of Applegate–Lagarias Conjecture C and verification instructions.
