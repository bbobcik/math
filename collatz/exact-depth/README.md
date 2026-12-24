# Exact-depth asymptotics and parity statistics in pruned 3x+1 trees

**Boleslav Bobčík** · [Zenodo DOI 10.5281/zenodo.25610713](https://doi.org/10.5281/zenodo.25610713) · [Preprint](paper/exact-depth.tex) · [Illustrated synopsis](synopsis/) · [Research story](origins/) · [Lean statements](../formal/Collatz/ExactDepth.lean)

For almost every ternary unit root the weight of a uniformly chosen leaf approaches the binomial law with parameters $k$ and $1/4$ in total variation. The proof estimates the errors jointly over all weights. A separate pattern theorem applies to every eligible root, including 1.

[Garcia-Labiad’s Theorem 1.1](https://doi.org/10.5281/zenodo.25507978) already gives the individual-depth tree-size limit. Lean verifies all positive exponents below $53/10000$ for tree size and $53/10106$ for the joint estimate. With the observed-time bound of Lemma 3.1 as an explicit hypothesis, Lean gives every positive exponent below $1/25$ and $1/27$, respectively. The final argument of Appendix B gives a written refinement of the joint exponent to every positive value below $1/25$ under that same input. See the [literature and proof comparisons](RELATED.md) for the status of C′ and the Limit Function Conjecture.

## Build the paper and companions

Run `python3 paper/build.py all` from this directory with Tectonic on the executable path. The first run may download TeX packages. The [version file](paper/version.tex) controls all printed versions, PDF metadata and asset names.

| Document | Local output for version 1.0.0 |
|---|---|
| Exact-depth asymptotics and parity statistics in pruned 3x+1 trees | `paper/build/exact-depth-v1.0.0.pdf` |
| The odds in a Collatz tree | `synopsis/build/exact-depth-synopsis-v1.0.0.pdf` |
| How the depth entered the proof | `origins/build/exact-depth-origins-v1.0.0.pdf` |

Run `python3 paper/build.py prepare` to rebuild all three documents and collect the unsigned PDFs and `SHA256SUMS` together in `paper/build/exact-depth-v1.0.0/`. Run `sha256sum -c SHA256SUMS` inside that directory to check the set. The command stops before replacing a set containing signatures.

The [signed GitHub release](https://github.com/bbobcik/math/releases/tag/exact-depth-v1.0.0) includes a manifest covering both the PDFs and the tagged sources. To verify it, follow the [signature checks](../../README.md#verify-the-conjecture-c-release) with `exact-depth*-v1.0.0.pdf` as the file pattern. The paper has its own version sequence. A revision to any document advances the shared version for the set. For release, use the three PDFs from the same revision, their detached signatures, `SHA256SUMS` and its detached signature. GitHub provides the repository sources at the tag.

The drawings and the linked notation index are in the TeX sources. The proof uses the stationary entropy theorem and finite digit estimates of [Uniform growth of pruned 3x+1 trees, version 1.1.0](https://doi.org/10.5281/zenodo.25601109).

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

[The scalar certificate](verification/envelope.py) uses rational arithmetic to check the entropy margin for the observed-time estimate. [The digit comparison](verification/retained.py) checks convolution and weighted square inequalities on finite examples through depth six. These checks do not prove the asymptotic statements.

## Reading the proofs

All unqualified names below belong to `Collatz.InverseTree`. In Lean an odd tick includes the halving. A trit is a base-three digit.

| Passage | Sources | Content |
|---|---|---|
| §§1–3 | [DepthStatement](../formal/Collatz/DepthStatement.lean), [ExactDepth](../formal/Collatz/ExactDepth.lean) | The common density and both mean and pointwise bounds. The sum distance is twice total variation. |
| §4 and Appendix A | [ClockedNoise](../formal/Collatz/ClockedNoise.lean), [ClockedDecay](../formal/Collatz/ClockedDecay.lean), [PositiveProfile](../formal/Collatz/PositiveProfile.lean) | Bias conditional on elapsed time and positivity of the quarter-law density. |
| §4 and §6 | [ObservedTotal](../formal/Collatz/ObservedTotal.lean), [ExactDepth](../formal/Collatz/ExactDepth.lean) | The observed chi-square divergence equals twice the conditional squared signal. The stronger decay bound is an explicit premise of the rate transfer. |
| §5 | [DepthMean](../formal/Collatz/DepthMean.lean), [DepthAlmost](../formal/Collatz/DepthAlmost.lean) | The unweighted estimates, including the stronger power bound in `ae_depth_power`. |
| §6 and Appendix B | [MarkedClock](../formal/Collatz/MarkedClock.lean), [MarkedMaximal](../formal/Collatz/MarkedMaximal.lean), [JointLimit](../formal/Collatz/JointLimit.lean), [OddCounts](../formal/Collatz/OddCounts.lean) | Joint error over weights, normalization by tree size and bounds for arbitrary weight events. |
| §7 and Appendix C | [UniquePressure](../formal/Collatz/UniquePressure.lean), [PatternStatement](../formal/Collatz/PatternStatement.lean), [PatternRoots](../formal/Collatz/PatternRoots.lean) | The equality case, overlapping occurrences and the exceptional set over all long intervals. |
| §8 | [DensityEquivalence](../formal/Collatz/DensityEquivalence.lean), [SharpRoots](../formal/Collatz/SharpRoots.lean) | Equivalence of uniform bounds for tree counts, residue masses and the density. |
