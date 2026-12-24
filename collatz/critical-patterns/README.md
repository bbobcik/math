# Critical parity statistics in weighted pruned 3x+1 trees

Choose a path of length $k$ with probability proportional to $(3/2)^m$,
where $m$ counts odd moves. Which combinations of pattern frequencies
can occur without exponential loss? Theorem 1.1 gives a line segment.
In the coordinates for single ones and adjacent pairs it has equation
$y=(4x-1)/3$ for $1/3\le x\le1$.

| Document | Source | Reading route |
|---|---|---|
| Critical parity statistics in weighted pruned 3x+1 trees | [Preprint](paper/critical-patterns.tex) | Statements in §1, equality in §4 and the two directions of the proof in §5 |
| When the odds change | [Illustrated guide](synopsis/synopsis.tex) | Seven leaves and two ways to get two thirds ones |
| The second equality case | [Research story](origins/origins.tex) | From binary operations to the critical weight |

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
| `rigidity` | A common coefficient works for every finite gap cylinder. |
| `identify` | The mean attains the budget. The law has the stated mixture. |
| `mixture_mean` | Geometric gap proportion $\lambda$ gives mean $1+2\lambda$. |
| `tick_segment` | Every gap cylinder has the corresponding mass per tick under a single tick mixture. |
| `adjacent` | The gap-one probability divided by $a$ equals $(4/a-1)/3$. |

Index zero encodes a gap of length one. The finite-family reduction,
growth comparisons, arbitrary word and interval estimates and
attainment are written proofs. Neither main theorem is claimed as a
complete Lean formalization.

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
depth nine. It verifies the seven displayed paths, the layer means and
the change of weights at every possible even-count threshold at the
specified roots for $w=8/5,2,7$. These tests have no asymptotic force.
