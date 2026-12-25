# Verifying uniform exact-depth limits and parity laws

The [Lean package](../../marked/) has two public imports.
[Marked](../../marked/Marked.lean) is the signed estimate.
[Profile](../../marked/Profile.lean) imports it and proves the tree
results. The [proof map](../../marked/README.md) follows the argument
from signed tests through to the conditioned and infinite path laws.

## Reproduce the checks

Use a fresh copy of the repository, Bash, Git, Elan and Python 3
with assertions enabled. On Linux, from the repository root, run

```sh
collatz/uniform-limits/verification/cache.sh
collatz/uniform-limits/verification/verify.sh
python3 -B collatz/uniform-limits/verification/kernels.py
```

The first command is optional. It requests cached mathlib imports
and their dependencies. Allow network access and several gigabytes
of local disk space on the first run. The separate Lake project
[locks](../../marked/lake-manifest.json) Lean 4.36.0, mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and
[singletaps v2.0.0](https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime).
Use this project for the checks, including the consumer files. The
older preprints use a different Lean version.

As a guide, allow about 10–15 minutes for `verify.sh` and 2–5 minutes
for `kernels.py` on a Linux workstation with cached dependencies.
The first figure includes the fresh kernel replay. Building the
upstream proof from source and downloading mathlib can add
considerable time on a new machine.

[verify.sh](verify.sh) runs the finite checks below, builds both
libraries, checks the upstream revision and copyright notice, and
elaborates each local file and all three consumers with
`-DwarningAsError=true`. Lake may also print advice about migration
to Lean's module system. In [Check.lean](Check.lean) the audit visits
every declaration from the local library modules by module of origin.
For each one it follows transitive dependencies, including the
third-party proof. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. The script ends with
`lake env leanchecker -v --fresh Profile` using one Lean thread.
This replays the imported environment in an empty kernel.
A successful compilation alone omits this step.

[kernels.py](kernels.py) performs a separate check on the proof terms
of 53 explicitly named results and their dependencies. On Linux it
uses `leanexport`, `nanoda_bin`, `con-leche` and `con-ron` from the
pinned toolchain. It checks the export format, target records and axiom
set, runs all three readers on the same file, and removes the temporary
export. It does not claim coverage of unrelated declarations.

## Compare statements with the mathematical problem

[Prior.lean](Prior.lean) imports only the third-party proof and Lean's
axiom inspector. It recovers the limit at fixed precision and uniform
convergence of the class means as the precision increases. This
comparison needs none of the new results on actual levels.

The other checks import the library as a reader would. No library
theorem imports a check file.

| Consumer | What to inspect |
|---|---|
| [check_target](../../marked/Check.lean) | All binary words, the first trit, an arbitrary signed integer root, and a bounded test chosen after the constants. |
| [levels, cylinders, extremes, profiles](Check.lean) | Each forward vertex passes the pruning test. Both pairs of limits use ordinary convergence. `W n` fixes $n+1$ trits. The group is the units of the 3-adic integers with probability Haar measure. |
| [oscillation, recursion](Check.lean) | Both continuity bounds use $n+1$ digits for depth $n$. The profile equation permits odd predecessors only at residues 2 and 8 modulo 9. |
| [paired](Check.lean) | One depth cutoff works for every pair. The root witnessing sharpness can depend on the pair, but stays fixed as depth grows. |
| [first_population](Check.lean) | The all-even path from $2^k$ first reaches 1 after exactly $k$ ticks. The first-visit count is positive even at depth zero. |
| [signed_sum, single_bin, mean, sharp](Check.lean) | The histogram counts starting integers, with parities read before the ticks. The translated term has sign previous minus current. The sum includes bin $k+1$. Total variation uses the factor $1/2$. |
| [orders, variance_term, relative](Check.lean) | The signed polynomial through order $s$ can reach bin $k+s$. The variance is centered at the actual mean. The central window uses one depth cutoff for all roots and totals. |
| [running, fixed_total](Check.lean) | One nonnegative table gives both word marginals and the maximum-error estimate for all real thresholds at once. The fixed-total row denominator is an integer count. |
| [streams](Check.lean) | One measure on pairs of streams works at every time. The law of a prefix uses the profile at its endpoint. The eventual equality concerns whole block totals. |

The paper identifies the law of a random ternary series by integrating
over word classes. The Lean proof gets the required class integrals
from consistency of the class means and uniform convergence. The
extra series identification and the deduction for arbitrary cumulants
by a formal logarithm are written arguments. Lean proves the two
first-edge equations and the sharpness bound for each integer pair.
The Haar measure bound, the signed class integrals and the probabilistic
limit theorems deduced from the coupling are written consequences. The proof of the sharp
variation law needs only an $O(k^{-1})$ error in the height of the
binomial peak. The paper also records a sharper elementary estimate.

## Finite checks without Lean

From this directory the following need only the Python standard library.

```sh
python3 -B counts.py
python3 -B orders.py
python3 -B deductions.py
python3 -B coupling.py
```

- [counts.py](counts.py) compares independent forward and backward
  enumerations for signed roots through depth 11. It tests first visits
  to 1 through depth 18, the signed telescope, endpoint tests, lifting
  of residues, histogram identities, the illustrations and exact
  averages over complete periods of the root. It also checks 520 forced
  histograms and the finite mean at root 1 and depth 40.
- [orders.py](orders.py) divides the count polynomial at $z=1$,
  compares the coefficients with the centered recurrence through
  order five and checks cancellation of all retained moments.
- [deductions.py](deductions.py) checks the written arguments in
  [§5.2](../paper/limits.tex), [§6.6](../paper/correction.tex) and
  [§B.1](../paper/orders.tex). It sums
  geometric gaps over a period to compute the exact series law through
  five ternary digits and compares it with level integrals through
  depth eight. It solves the two class recursions through modulus 27
  and checks that finer integrals sum to the coarser ones. It checks
  the formal logarithm through order eight
  against a recurrence for cumulants from the moments of actual levels
  through depth 20.
- [coupling.py](coupling.py) constructs exact rational tables, checking
  both marginals after each adjustment. It compares the two ways of
  drawing a common completion, tests all attainable totals in the
  small examples and checks the union bound on the same table over
  the full range of relevant thresholds.

The finite examples use small blocks. The analytic estimate fixes
$b=2^{60}$. These computations test identities and conventions.
They give no numerical depth of onset for the asymptotic bounds.
