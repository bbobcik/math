# Verifying the binary triple minimum

Start in `collatz/binary-triples`. The paper and the two companion
documents build independently of Lean. The Lean proof and the integer
reproduction can also be run separately.

## Check the theorem statements

Read [Observation](../../triples/Triples/Observation.lean) first.
`Step` has an odd quotient and a positive exponent. Together they
specify the exact odd map. Only indices below $N$ are charged or
required to be pairwise distinct. `Segment` retains the weak comparison
at $N$. The field `Excursion.above` compares with time zero at every
positive time through $N$. The functions on natural numbers may have
arbitrary values after the observation.

[Minimum](../../triples/Triples/Minimum.lean) proves attainment before
using a minimizer. [Check.lean](Check.lean) imports the public library,
expands the two means and the twelve corrections, and checks eventual
existence in the threshold statement. It also checks the endpoint-only
bound and construction. The general estimate for growing widths is
stated as a uniform lower bound on every admissible path. The endpoint
limit follows by comparison with the excursion upper bound. These
are useful stronger forms of the lower estimates in the paper.

## Build and replay

Use Bash, Git and Elan on a 64-bit Linux system. The first run needs
access to the pinned toolchain and package sources. Allow substantial
disk space for mathlib and time for kernel reduction. A build from
source can take hours. The checked-in data suffice for all Lean proofs.

```sh
verification/cache.sh
LEAN_NUM_THREADS=4 verification/verify.sh
```

[cache.sh](cache.sh) downloads the mathlib cache and can be omitted.
Keep the manifest. The package pins Lean 4.35.0-rc3, mathlib
`5e0c4e5239cb0a2d86d68a884bf52cfd963fce22` and Subspace Theorems
`e345643c2531c6902c38d316c3490f5b55b182cc`.
[verify.sh](verify.sh) builds the library with warnings treated as
errors, checks dependency revisions and license, and checks both
consumers. [The library consumer](../../triples/Check.lean) collects
transitive axioms of every declaration in the imported local modules.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
The expected count for this version is 8,166 declarations in 174 modules.

The first replay starts with an empty environment for `Triples.AgeBound`,
including the imported proof of Evertse's result. The second replays
each local module against its imports. This split limits memory use.
Both use Lean's own kernel. Neither is an independent implementation
of the kernel. See the [proof map](../../triples/) and [§9](../paper/verification.tex)
for the correspondence with the paper.

## Reconstruct the finite data

Use Bash, Python 3.10 or later with assertions enabled, a C++17
compiler, and the standard diff utilities. No Python packages are needed.

```sh
verification/reproduce.sh
```

[The script](reproduce.sh) generates a temporary tree, compares the
packed ranks and generated Lean files byte for byte, and removes only
its temporary files. It does not modify the proof sources.

| Source | Test |
|---|---|
| [sieve.py](sieve.py) | Reconstruct the 25 simultaneous deletions, 22 surviving cells and the twelve-bit implication for 805. |
| [small.py](small.py) and [orbits.py](orbits.py) | Split the descent tests into intervals and label the forward closure of 23 exceptional starts. The 124 labels include transients. |
| [potentials.cpp](potentials.cpp) and [grid.py](grid.py) | Relax the seven systems of inequalities, then pack the resulting vertex values and generate the subdivisions. |
| [origins.py](origins.py) | Produce the membership hints for Appendix B, including the complement. |
| [replay.py](replay.py) | Derive the phases separately, enumerate the small cycles, check all 6,619,136 candidate edges from the supplied potentials and recompute the origins and slope tests. |

The replay visits 2,940,327 eligible small starts across the seven cases.
In the negative denominator-23 case 7,820 of 1,002,984 reach 2743.
The least running four-bit weight is $-213$. The latest first visit
among those reaching 2743 is at step 85. All but 2451 and 2743 fail
a prefix comparison by step 69.

The positive lifts in the replay check all twelve remainders, four
switches and three endpoint examples. They test attainability on
specific paths. Minimality for arbitrary paths requires the proofs
in §§4–8. Neither the compiler producing the potentials nor the
generators are trusted by the Lean theorems.

[Licenses](../../../LICENSE.md)
