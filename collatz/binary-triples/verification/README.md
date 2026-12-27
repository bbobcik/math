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
bound and construction. A separate check derives the cell transition
from the source margin alone, as in §4.1. The general estimate for growing widths is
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

The first replay starts with an empty environment for `Triples.AgeBound`,
including the imported proof of Evertse's result. The second replays
each local module against its imports. This split limits memory use.
Both use Lean's own kernel. Neither is an independent implementation
of the kernel. See the [proof map](../../triples/) and [§9](../paper/verification.tex)
for the correspondence with the paper.

## Continuous integration

Changes to the Lean package or verification inputs run the finite
reproduction and `verification/verify.sh --build-only`. This builds the
proofs and checks both consumers, including the axiom audit. Documentation
edits alone do not start a build.

For a release, select **Run workflow** in
[Verify binary triples](https://github.com/bbobcik/math/actions/workflows/binary-triples.yml)
on the branch containing the release candidate before tagging. This also runs both kernel replays.
Locally, `verification/verify.sh` without arguments includes both replays.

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

The C++ program prints its graph sizes and maximum potentials to standard
error. The Python check reads the proposed labels from standard input.
It derives the phases from the tail test, reconstructs the possible
words and successors, and counts each inequality after checking it.
Each bin gives four tests even when candidates share a destination.
Compare the signed denominators, vertex counts, edge tests and maxima
with the table in [Appendix A.3](../paper/graphs.tex).

The replay visits 2,940,327 eligible small starts across the seven cases.
In the negative denominator-23 case 7,820 of 1,002,984 reach 2743.
The least running four-bit weight is $-213$. The latest first visit
among those reaching 2743 is at step 85. All but 2451 and 2743 fail
a prefix comparison by step 69.

The positive lifts in the replay check all twelve remainders, four
switches at widths of at least 24 bits and three endpoint examples. Two additional
switches and all twelve table lifts test the upper bounds at widths 1
through 23. These examples test specific paths. Minimality for arbitrary
paths requires the proofs in §§4–8. Neither the compiler producing the potentials nor the
generators are trusted by the Lean theorems.

## Verification record

On 26 December 2026 the following checks ran on 64-bit Linux with Lean 4.35.0-rc3
(`470d5ce1400764999581fd26d5d72b00d990b0f4`) and Lake 5.0.0-src.
The build used a separate copy of the sources and the pinned dependencies
above. It reused the mathlib cache. It began without build products for
either `Triples` or Subspace Theorems and rebuilt the imported arithmetic
proof from source. Both dependency revisions and the upstream license
matched.

| Check | Observed result |
|---|---|
| Library and consumers | `lake build Triples` and both `Check.lean` files passed with warnings treated as errors. |
| Transitive axiom check | `Checked 8165 declarations from 174 local modules`. No axiom outside the permitted three occurred. |
| Arithmetic replay | `leanchecker -v --fresh Triples.AgeBound` passed, including the imported proof of Evertse's Corollary 2. |
| Local replay | `leanchecker -v Triples` passed. The replay list matched all 174 source modules exactly. |
| Integer reproduction | All 1,654,784 vertices and 6,619,136 edge tests passed. The generated Lean files and packed ranks matched byte for byte. |

For each of `narrow_limit`, `wide_exact`, `wide_limit`,
`threshold_exponent`, `endpoint_lower` and `endpoint_counterexample`,
`#print axioms` reported `[propext, Classical.choice, Quot.sound]`.

The separate referee computation checked the proposed potentials with
another implementation of the edge tests. Its counts and maximum
potentials agreed in every graph. The Lean build and both kernel replays
above were performed separately from that review.

### Identifying the checked sources

With LF line endings, the following command from `collatz/` gives the
SHA-256 digest of the sorted checksums of the 174 modules, two consumers
and three build inputs. The first digest identifies the sources used for
the 26 December kernel replays. The dependency revisions are fixed by the manifest.

```bash
{ find triples/Triples -name '*.lean' -type f
  printf '%s\n' triples/{Triples.lean,Check.lean,lakefile.toml,lake-manifest.json,lean-toolchain} binary-triples/verification/Check.lean
} | LC_ALL=C sort | xargs sha256sum | sha256sum
```

```text
74183c85e5fe963b30968669d74df4825a1ef316211d1ee9b2569ca6d66d96c8
```

On 27 December 2026 we added explanatory comments to 61 Lean files.
A comparison of all 174 modules and both consumers with the sources
above confirmed that the Lean code was unchanged. We rebuilt the library
with cached dependencies and ran both consumers again. The axiom check
again covered 8,165 declarations in 174 modules. Before publication we
also reran both kernel replays locally using the verification script
from the signed tag. The fresh arithmetic replay passed and the local
replay covered exactly the 174 tagged modules.

The [separate GitHub build](https://github.com/bbobcik/math/actions/runs/52040200829)
reproduced the finite data, built the same Lean sources and checked both
consumers. The two replay results above come from the local run.

The same command gives the following digest for the commented sources.

```text
2954307cc7561cfa8e1b65359f3c579f2943de764ea71381b5db029ca6d36ae7
```

[Licenses](../../../LICENSE.md)
