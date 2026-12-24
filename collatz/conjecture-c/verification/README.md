# Verify Conjecture C

For a full independent rebuild on Linux or WSL 2, follow the [second-machine plan](reproduction/SECOND-MACHINE.txt).

Use a clean checkout with Bash, Python 3.8 or later, Git and Elan.
From the repository root run

```sh
(cd collatz/formal && lake exe cache get)
collatz/conjecture-c/verification/verify.sh
```

The cache download saves compiling mathlib. The first run needs network access
to obtain the pinned toolchain and dependencies. The [CI workflow](../../../.github/workflows/conjecture-c.yml)
requests only the mathlib imports used by the project and their dependencies.

## What the checks establish

1. [The finite census](inverse_trees.py) compares two exact integer computations for
   every residue modulo $3^{k+1}$ from depth zero through ten. One recurses on
   inverse branches. The other chooses the positions of odd steps and reconstructs
   the eligible roots by modular arithmetic. The sum over one period must be
   $2\cdot4^k$. The extrema at positive depths are compared with Applegate and
   Lagarias, [Table 1, p. 9](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=9).
   The final row has 118,098 eligible root classes, minimum 9 and maximum 32.
2. Through depth seven the same program also runs the forward map on signed
   integers. For $|a|<3^{k+1}$ it suffices to enumerate
   $|x|\le 2^k(3^{k+1}-1)$ because $|x|\le 2|T(x)|$ at each step.
   A start prime to three stays prime to three. Only the comparison with the
   inverse counts uses reduction of the target modulo the period.
3. Lake builds [the public library](../../formal/Collatz.lean).
   [Check.lean](Check.lean) restates the signed sets and tests finiteness,
   the sum over weights, both limits and moving roots against the exported theorem types. It rejects
   transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`
   for the seven listed declarations.
4. Lean's kernel replays the compiled modules under the `Collatz` prefix against
   their imported environments. The output lists each replayed module.
   This uses the same kernel as the build.

All steps must exit successfully. The finite checks exercise the counting conventions.
The [formal proof](../../formal/) establishes the asymptotic result.
For the census alone, run `python3 collatz/conjecture-c/verification/inverse_trees.py`.
