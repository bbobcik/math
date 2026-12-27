# Exact-depth asymptotics and parity statistics in pruned 3x+1 trees

**Boleslav Bobčík** · [Zenodo · all versions · 10.5281/zenodo.25610712](https://doi.org/10.5281/zenodo.25610712) · [v1.1.0](https://doi.org/10.5281/zenodo.25613290) · [Signed release v1.1.0](https://github.com/bbobcik/math/releases/tag/exact-depth-v1.1.0) · [Related research](../RELATED.md)

[Manuscript](paper/exact-depth.tex) · [Illustrated synopsis](synopsis/) · [Research story](origins/) · [Lean statements](../formal/Collatz/ExactDepth.lean)

[Build the paper](#build-the-paper-and-companions) · [Verify the proof](#verify-the-supplement)

## Leaf weights and parity patterns

Choose a leaf uniformly at depth $k$. Its weight is the number of odd steps
on the path to the root. For almost every 3-adic unit root, the distribution
of this weight approaches $\mathrm{Bin}(k,1/4)$ in total variation. The proof
bounds the errors jointly over all weights. The pattern theorem applies to
every eligible root, including 1.

[Garcia-Labiad’s Theorem 1.1](https://doi.org/10.5281/zenodo.25507978)
gives the individual-depth tree-size limit. The table lists the upper
endpoints for the error exponents. Each bound holds for every positive
exponent strictly below the stated endpoint. Theorem 4.2 transfers a digit estimate with
exponent $\kappa$ to every exponent below $(\kappa-1)/2$. Tree size and
joint error are controlled in mean and almost surely. The total variation
statement holds at almost every fixed root.

| Proof | Tree size | Joint error and total variation |
|---|---|---|
| Written, Appendices A.3 and B.3 | $1/25$ | $1/25$ |
| Written, Appendices A.2 and B.3 | $1/40$ | $1/40$ |
| Written, Lean digit bound and Appendix B.3 | $53/10000$ | $53/10000$ |
| Lean, unconditional | $53/10000$ | $53/10106$ |
| Lean, assuming the elapsed-time estimate in Garcia-Labiad’s Lemma 3.1 | $1/25$ | $1/27$ |

See the [literature and proof comparisons](RELATED.md) for the status of
C′ and the Limit Function Conjecture.

## Build the paper and companions

Run `python3 paper/build.py all` from this directory with Tectonic on the executable path. The first run may download TeX packages. The [version file](paper/version.tex) controls all printed versions, PDF metadata and asset names.

| Document | Local output for version 1.1.0 |
|---|---|
| Exact-depth asymptotics and parity statistics in pruned 3x+1 trees | `paper/build/exact-depth-v1.1.0.pdf` |
| The odds in a Collatz tree | `synopsis/build/exact-depth-synopsis-v1.1.0.pdf` |
| How the depth entered the proof | `origins/build/exact-depth-origins-v1.1.0.pdf` |

To collect the three unsigned PDFs and their local checksums, run
`python3 paper/build.py prepare`. In `paper/build/exact-depth-v1.1.0/`,
run `sha256sum -c SHA256SUMS` to check the set. The command that prepares
the PDFs stops before replacing a set containing signatures.

The [signed release manifest](../../README.md#verify-a-release) also covers
the tagged sources. The three documents share a version number independent
of the Conjecture C releases.

The drawings and the linked notation index are in the TeX sources. The proof uses the stationary entropy theorem and finite digit estimates of [Uniform growth of pruned 3x+1 trees, version 1.1.1](https://doi.org/10.5281/zenodo.25610570).

## Verify the supplement

Run from the [Lean project](../formal/) with Elan, Git and Python 3. The toolchain and Lake manifest pin the dependencies. The cache command is for a new checkout.

~~~sh
lake exe cache get
lake build Collatz
lake env lean -DwarningAsError=true ../exact-depth/verification/Check.lean
python3 -B ../exact-depth/verification/counts.py
python3 -B ../exact-depth/verification/envelope.py
python3 -B ../exact-depth/verification/retained.py
LEAN_NUM_THREADS=1 lake env leanchecker -v Collatz
~~~

[Check.lean](verification/Check.lean) displays the statements and rejects dependencies outside the standard three axioms. The last command replays the compiled project modules with Lean's checker.

[The finite check](verification/counts.py) compares inverse counts with forward enumeration through depth nine at the 14 positive roots prime to three up to 20. It also checks the digit decomposition in §5 at every weight, unit residue and digit position through depth six using rational arithmetic. These tests cover the counting conventions and the final auxiliary success.

[The scalar certificate](verification/envelope.py) uses rational arithmetic to check the entropy margin for the elapsed-time estimate. [The digit comparison](verification/retained.py) checks convolution and weighted square inequalities on finite examples through depth six. These checks do not prove the asymptotic statements.

## Reading the proofs

All unqualified names below belong to `Collatz.InverseTree`. In Lean an odd tick includes the halving. A trit is a base-three digit.

| Passage | Sources | Content |
|---|---|---|
| §§1–3 | [DepthStatement](../formal/Collatz/DepthStatement.lean), [ExactDepth](../formal/Collatz/ExactDepth.lean) | The common density and the Lean ranges in the table above. The sum distance is twice total variation. |
| §4 and Appendix A | [ClockedNoise](../formal/Collatz/ClockedNoise.lean), [ClockedDecay](../formal/Collatz/ClockedDecay.lean), [PositiveProfile](../formal/Collatz/PositiveProfile.lean) | Bias conditional on elapsed time and positivity of the quarter-law density. |
| §4 and §6 | [ObservedTotal](../formal/Collatz/ObservedTotal.lean), [ExactDepth](../formal/Collatz/ExactDepth.lean) | The observed chi-square divergence equals twice the conditional squared signal. The stronger decay bound is an explicit premise of the rate transfer. |
| §5 | [DepthMean](../formal/Collatz/DepthMean.lean), [DepthAlmost](../formal/Collatz/DepthAlmost.lean) | The unweighted estimates, including the stronger power bound in `ae_depth_power`. |
| §6 and Appendix B.4 | [MarkedClock](../formal/Collatz/MarkedClock.lean), [MarkedMaximal](../formal/Collatz/MarkedMaximal.lean), [JointLimit](../formal/Collatz/JointLimit.lean), [OddCounts](../formal/Collatz/OddCounts.lean) | Joint error over weights, normalization by tree size and bounds for arbitrary weight events. |
| §7 and Appendix C | [UniquePressure](../formal/Collatz/UniquePressure.lean), [PatternStatement](../formal/Collatz/PatternStatement.lean), [PatternRoots](../formal/Collatz/PatternRoots.lean) | The equality case, overlapping occurrences and the exceptional set over all long intervals. |
| §8 | [DensityEquivalence](../formal/Collatz/DensityEquivalence.lean), [SharpRoots](../formal/Collatz/SharpRoots.lean) | Equivalence of uniform bounds for tree counts, residue masses and the density. |


The Lean proof truncates the elapsed time in [ClockTruncation](../formal/Collatz/ClockTruncation.lean)
and uses [triangular discrimination](../formal/Collatz/TriangularDistance.lean)
where §4 uses relative entropy and Pinsker’s inequality. For patterns,
[PatternMeans](../formal/Collatz/PatternMeans.lean) starts with words bounded
by ones and removes boundary zeros by induction. Appendix C treats zero runs
directly. The digit-by-digit comparison in §6 and Appendix B.3 is a written proof.
