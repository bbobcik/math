# Checking the Collatz preprints in Lean

From this directory, with Elan and Git installed, run

```sh
lake exe cache get
lake build Collatz
```

The first command fetches compiled dependencies. The toolchain file selects Lean 4.37.1
and the Lake manifest pins mathlib and its dependencies.

## Uniform growth of pruned 3x+1 trees

The library imports
[TreeStatement](Collatz/TreeStatement.lean), which defines the question directly on integers.

| Declaration in `Collatz.TreeStatement` | What to check |
|---|---|
| `T`, `level`, `sizes` | Each odd step includes one halving. Pruning applies at every time from zero through the depth. |
| `Nstar`, `weightCount`, `by_weight` | The signed leaf count $N_k^*(a)$ is the sum of the gap counts $w_j^k(a)$ at the nonnegative representative. See the [weight interpretation](../conjecture-c/paper/trees.tex). |
| `finite_level` | The sets are finite, so the convention for infinite cardinalities cannot change the count. |
| `sizes_eq` | The finite table contains every attainable count and each entry has an integer witness. |
| `limits` | The two extremal limits are both 4/3. |
| `moving` | The root can be any function of depth taking values prime to three. |

[TreeExtremes](Collatz/TreeExtremes.lean) defines `Collatz.InverseTree.Nminus` and `Nplus` for $N^-(k)$ and $N^+(k)$. It connects the table to the uniform logarithmic
estimate in [ConjectureCProof](Collatz/ConjectureCProof.lean).
The conversion to real powers uses positive counts. The limit at infinity is independent
of the value of the expression at depth zero.

## Exact-depth asymptotics and parity statistics

The same library exports the [exact-depth results](Collatz/ExactDepth.lean).
The [paper and verification guide](../exact-depth/) maps the theorems to
their declarations and gives the finite checks and replay commands.

## Critical parity statistics

[CriticalPressure](Collatz/CriticalPressure.lean) proves the stationary
equality case and its consequences for gap cylinders at weight $3/2$.
The [verification guide](../critical-patterns/) distinguishes this result
from the written proof for finite paths and long intervals.
