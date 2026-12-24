# Changelog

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
