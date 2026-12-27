# Critical parity statistics in weighted pruned 3x+1 trees

**Boleslav Bobčík** · [Zenodo · all versions · 10.5281/zenodo.25614404](https://doi.org/10.5281/zenodo.25614404) · [v1.0.0](https://doi.org/10.5281/zenodo.25614405) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/critical-patterns-v1.0.0) · [Related research](../RELATED.md)

Choose a path of length $k$ with probability proportional to $(3/2)^m$,
where $m$ counts odd moves. Which combinations of pattern frequencies
can occur without exponential loss? At the fixed root $-1$ the answer
is a line segment. Every root has exponential suppression away from it.
At Haar-almost every 3-adic unit root, only the Bernoulli endpoint of
bias $1/3$ remains. This last assertion gives no conclusion at a
specified positive integer.

In the coordinates for single ones and adjacent pairs the segment has equation
$y=(4x-1)/3$ for $1/3\le x\le1$.

| Document | Source | Reading route |
|---|---|---|
| Critical parity statistics in weighted pruned 3x+1 trees | [Preprint](paper/critical-patterns.tex) | Statements in §1, equality in §4 and the three parts of Theorem 1.1 in §5 |
| When the odds change | [Illustrated guide](synopsis/synopsis.tex) | Seven leaves and two ways to get two thirds ones |
| The second equality case | [Research story](origins/origins.tex) | From binary operations to the critical weight |

[Proof comparisons and review guide](REVIEW.md)

## Build the documents

With Python 3 and Tectonic, run the following from this directory.

~~~sh
python3 paper/build.py all
~~~

Each document has a separate ignored build directory. Use
"critical-patterns", "synopsis" or "origins" in place of "all" for one
document. The three PDFs use [one version](paper/version.tex).
The "prepare" target gathers unsigned copies and a checksum manifest
in a separate folder. It refuses to overwrite a folder with signatures.

## Verify the supplement

The Lean library checks the stationary part of Lemma 4.1 at the
critical weight. The input is a finite-mean stationary gap law,
a bound $a$ on its mean, and residual entropy rate at least
$(a-1)\log(3/2)$. In [CriticalPressure.lean](../formal/Collatz/CriticalPressure.lean)
the namespace is `StationaryWords.Critical`.

| Declaration | Conclusion |
|---|---|
| `extreme_bound` | An extreme optimizer is geometric or has gap one everywhere. |
| `test` | A continuous affine inequality at both candidates holds at every optimizer. |
| `rigidity` | A common coefficient works for every finite gap cylinder. |
| `identify` | The mean attains the budget. The law has the stated mixture. |
| `mixture_mean` | Geometric gap proportion $\lambda$ gives mean $1+2\lambda$. |
| `tick_segment` | Every gap cylinder has the corresponding mass per tick under a single tick mixture. |
| `adjacent` | The gap-one probability divided by $a$ equals $(4/a-1)/3$. |

Index zero encodes a gap of length one. Below the critical weight,
[Tilt.rigidity](../formal/Collatz/TiltPressure.lean) gives uniqueness,
[rare_intervals](../formal/Collatz/LongWindows.lean) bounds exceptional
mass and [weighted_patterns_of_lower](../formal/Collatz/ParityPatterns.lean)
assumes the uniform lower bound on the total. The critical finite-path
arguments, growth bounds and supercritical comparison are written proofs.
The distributional limit in §8.1 is conditional on two hypotheses at $-2$.

From this directory run the [forward enumeration](verification/forward.py)
and [statement and axiom checks](verification/Check.lean). The shared
project pins Lean 4.37.1 and mathlib.

~~~sh
python3 -B verification/forward.py
cd ../formal
lake exe cache get
lake build Collatz
lake env lean -DwarningAsError=true Collatz/CriticalPressure.lean
lake env lean -DwarningAsError=true ../critical-patterns/verification/Check.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Collatz
~~~

The Python check uses exact arithmetic for all unit root classes through
depth nine. It verifies the seven displayed paths, the layer means, the pooled count
of overlapping pairs 11, equality of words at $-1$ and $3^{k+1}-1$,
the first-doubling identity and the change of weights at every possible even-count threshold at the
specified roots for $w=8/5,2,7$. These tests have no asymptotic force.
