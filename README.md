# Mathematics

Mathematical preprints and Lean sources.

Boleslav Bobčík · <bolek@bobcik.com> · [Public repository](https://github.com/bbobcik/math)

[Changelog](CHANGELOG.md) · [Licensing](LICENSE.md) · [CC BY 4.0 for documents and illustrations](LICENSES/CC-BY-4.0.txt) · [MIT for code and Lean proofs](LICENSES/MIT.txt)

## Collatz

[Related Collatz research](collatz/RELATED.md) · [Counting conventions and results](collatz/)

For each published paper, the all-versions DOI opens the latest Zenodo record.
The version link opens the exact preprint listed below. The signed GitHub release also includes
the illustrated synopsis, the research story and the files needed to
[verify the release](#verify-a-release).

### Uniform growth of pruned 3x+1 trees

| Document | PDF | TeX |
|---|---|---|
| Uniform growth of pruned 3x+1 trees | [Preprint · 33 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-v1.1.1.pdf) | [Source](collatz/conjecture-c/paper/conjecture-c.tex) |
| Counting backwards in Collatz trees | [Illustrated synopsis · 7 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-synopsis-v1.1.1.pdf) | [Source](collatz/conjecture-c/synopsis/synopsis.tex) |
| From binary digits to Conjecture C | [Research story · 5 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-origins-v1.1.1.pdf) | [Source](collatz/conjecture-c/origins/origins.tex) |

[Zenodo · all versions · 10.5281/zenodo.25601108](https://doi.org/10.5281/zenodo.25601108) · [v1.1.1](https://doi.org/10.5281/zenodo.25610570) · [Signed release v1.1.1](https://github.com/bbobcik/math/releases/tag/conjecture-c-v1.1.1) · [Lean statements](collatz/formal/Collatz/TreeStatement.lean)

How fast can a pruned inverse tree grow? Even when the integer root varies
with depth, the smallest and largest trees have the same exponential growth
rate, $4/3$, provided the root is prime to three. This proves Applegate–Lagarias
Conjecture C. Whether every positive orbit reaches 1 remains open.

[Proof overview](collatz/conjecture-c/) · [Verification guide](collatz/conjecture-c/verification/)

### Exact-depth asymptotics and parity statistics in pruned 3x+1 trees

| Document | PDF | TeX |
|---|---|---|
| Exact-depth asymptotics and parity statistics in pruned 3x+1 trees | [Preprint · 20 pages](https://github.com/bbobcik/math/releases/download/exact-depth-v1.1.0/exact-depth-v1.1.0.pdf) | [Source](collatz/exact-depth/paper/exact-depth.tex) |
| The odds in a Collatz tree | [Illustrated synopsis · 6 pages](https://github.com/bbobcik/math/releases/download/exact-depth-v1.1.0/exact-depth-synopsis-v1.1.0.pdf) | [Source](collatz/exact-depth/synopsis/synopsis.tex) |
| How the depth entered the proof | [Research story · 5 pages](https://github.com/bbobcik/math/releases/download/exact-depth-v1.1.0/exact-depth-origins-v1.1.0.pdf) | [Source](collatz/exact-depth/origins/origins.tex) |

[Zenodo · all versions · 10.5281/zenodo.25610712](https://doi.org/10.5281/zenodo.25610712) · [v1.1.0](https://doi.org/10.5281/zenodo.25613290) · [Signed release v1.1.0](https://github.com/bbobcik/math/releases/tag/exact-depth-v1.1.0) · [Lean statements](collatz/formal/Collatz/ExactDepth.lean)

How many odd steps occur on a path to a uniformly chosen leaf at depth $k$?
For almost every 3-adic unit root, the distribution approaches
$\mathrm{Bin}(k,1/4)$ in total variation with error $O_a(k^{-u})$
for every $0<u<1/25$. The theorem on parity patterns
along long intervals holds for every eligible root, including 1.

[Proof overview](collatz/exact-depth/) · [Verification guide](collatz/exact-depth/README.md#verify-the-supplement)

### Critical parity statistics in weighted pruned 3x+1 trees

| Document | PDF | TeX |
|---|---|---|
| Critical parity statistics in weighted pruned 3x+1 trees | [Preprint · 13 pages](https://github.com/bbobcik/math/releases/download/critical-patterns-v1.0.0/critical-patterns-v1.0.0.pdf) | [Source](collatz/critical-patterns/paper/critical-patterns.tex) |
| When the odds change | [Illustrated synopsis · 5 pages](https://github.com/bbobcik/math/releases/download/critical-patterns-v1.0.0/critical-patterns-synopsis-v1.0.0.pdf) | [Source](collatz/critical-patterns/synopsis/synopsis.tex) |
| The second equality case | [Research story · 3 pages](https://github.com/bbobcik/math/releases/download/critical-patterns-v1.0.0/critical-patterns-origins-v1.0.0.pdf) | [Source](collatz/critical-patterns/origins/origins.tex) |

[Zenodo · all versions · 10.5281/zenodo.25614404](https://doi.org/10.5281/zenodo.25614404) · [v1.0.0](https://doi.org/10.5281/zenodo.25614405) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/critical-patterns-v1.0.0) · [Lean statements](collatz/formal/Collatz/CriticalPressure.lean)

Give a path with $m$ odd moves mass $(3/2)^m$. At the fixed root $-1$,
the joint frequencies of parity patterns attainable without exponential
loss form a line segment. At almost every 3-adic unit root, only the
Bernoulli endpoint of bias $1/3$ remains.

[Proof overview](collatz/critical-patterns/) · [Verification guide](collatz/critical-patterns/README.md#verify-the-supplement)

### Uniform exact-depth limits and sharp parity laws in pruned 3x+1 trees

| Document | PDF | TeX |
|---|---|---|
| Uniform exact-depth limits and sharp parity laws in pruned 3x+1 trees | [Preprint · 25 pages](https://github.com/bbobcik/math/releases/download/uniform-limits-v1.0.0/uniform-limits-v1.0.0.pdf) | [Source](collatz/uniform-limits/paper/uniform-limits.tex) |
| Keeping count in a Collatz tree | [Illustrated synopsis · 7 pages](https://github.com/bbobcik/math/releases/download/uniform-limits-v1.0.0/uniform-limits-synopsis-v1.0.0.pdf) | [Source](collatz/uniform-limits/synopsis/synopsis.tex) |
| The missing root | [Research story · 4 pages](https://github.com/bbobcik/math/releases/download/uniform-limits-v1.0.0/uniform-limits-origins-v1.0.0.pdf) | [Source](collatz/uniform-limits/origins/origins.tex) |

[Zenodo · all versions · 10.5281/zenodo.25619199](https://doi.org/10.5281/zenodo.25619199) · [v1.0.0](https://doi.org/10.5281/zenodo.25619200) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/uniform-limits-v1.0.0) · [Build the three PDFs](collatz/uniform-limits/README.md#build-the-documents) · [Lean statements](collatz/marked/Profile.lean)

The normalized size of a pruned level approaches a positive profile
uniformly over integer roots prime to three, including 1. This gives
the Applegate–Lagarias Extremal Limit Conjecture. For a uniform leaf,
the paper identifies the first correction to the binomial law of the
odd count and couples the running counts to sums of independent trials.

[Proof overview](collatz/uniform-limits/) · [Verification guide](collatz/uniform-limits/verification/) · [Review guide](collatz/uniform-limits/REVIEW.md)

### The threshold exponent for overlapping binary `111`s on Collatz excursions

| Document | PDF | TeX |
|---|---|---|
| The threshold exponent for overlapping binary `111`s on Collatz excursions | [Preprint · 25 pages](https://github.com/bbobcik/math/releases/download/binary-triples-v1.0.0/binary-triples-v1.0.0.pdf) | [Source](collatz/binary-triples/paper/binary-triples.tex) |
| Binary triples on a Collatz path | [Illustrated synopsis · 7 pages](https://github.com/bbobcik/math/releases/download/binary-triples-v1.0.0/binary-triples-synopsis-v1.0.0.pdf) | [Source](collatz/binary-triples/synopsis/synopsis.tex) |
| Four free rows | [Research story · 4 pages](https://github.com/bbobcik/math/releases/download/binary-triples-v1.0.0/binary-triples-origins-v1.0.0.pdf) | [Source](collatz/binary-triples/origins/origins.tex) |

[Zenodo · all versions · 10.5281/zenodo.25671283](https://doi.org/10.5281/zenodo.25671283) · [v1.0.0](https://doi.org/10.5281/zenodo.25671284) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/binary-triples-v1.0.0) · [Build the three PDFs](collatz/binary-triples/README.md#build-the-documents) · [Lean proof map](collatz/triples/)

Count overlapping copies of `111` in the lowest $K$ bits of each of the
$N$ odd inputs on a Collatz excursion. The minimum per input has two
different limits. For any target strictly between them, the least width
at which the minimum per input reaches or exceeds the target grows as $N^{1/2+o(1)}$. Above every fixed power
$N^{1/2+\epsilon}$ with $\epsilon>0$, the eventual minimum total has
an exact formula with twelve remainder cases.

[Proof overview](collatz/binary-triples/) · [Verification guide](collatz/binary-triples/verification/) · [Review guide](collatz/binary-triples/REVIEW.md)

### An exact minimum for odd Collatz inputs containing `111` in their low bits

[Zenodo · all versions · 10.5281/zenodo.25700639](https://doi.org/10.5281/zenodo.25700639) · [v1.0.0](https://doi.org/10.5281/zenodo.25700640) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/triple-hits-v1.0.0)

| Document | PDF | TeX |
|---|---|---|
| An exact minimum for odd Collatz inputs containing `111` in their low bits | [Preprint · 20 pages](https://github.com/bbobcik/math/releases/download/triple-hits-v1.0.0/triple-hits-v1.0.0.pdf) | [Source](collatz/triple-hits/paper/triple-hits.tex) |
| One count per odd input | [Illustrated synopsis · 6 pages](https://github.com/bbobcik/math/releases/download/triple-hits-v1.0.0/triple-hits-synopsis-v1.0.0.pdf) | [Source](collatz/triple-hits/synopsis/synopsis.tex) |
| One bit short | [Research story · 3 pages](https://github.com/bbobcik/math/releases/download/triple-hits-v1.0.0/triple-hits-origins-v1.0.0.pdf) | [Source](collatz/triple-hits/origins/origins.tex) |

Count each odd input whose lowest $K$ bits contain `111` once.
For $N\ge19$ odd operations ending at or above the start and every
finite $K\ge49$ the exact minimum is $\lfloor(2-\log_2 3)N\rfloor$,
even allowing earlier dips. At equality for $N\ge500$ the sharp
deadline for descent is 1, 4, 7 or 10 additional operations.

[Proof overview](collatz/triple-hits/) · [Lean proof map](collatz/hits/) · [Verification guide](collatz/triple-hits/verification/) · [Review guide](collatz/triple-hits/REVIEW.md)

### A single adjacent interchange decides first contact in Collatz paths

[Zenodo · all versions · 10.5281/zenodo.25702162](https://doi.org/10.5281/zenodo.25702162) · [v1.0.0](https://doi.org/10.5281/zenodo.25702163) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/interchange-v1.0.0) · [Build the three PDFs](collatz/interchange/#build-the-documents)

| Document | PDF | TeX |
|---|---|---|
| A single adjacent interchange decides first contact in Collatz paths | [Preprint · 27 pages](https://github.com/bbobcik/math/releases/download/interchange-v1.0.0/interchange-v1.0.0.pdf) | [Source](collatz/interchange/paper/interchange.tex) |
| Two neighboring bits | [Illustrated synopsis · 6 pages](https://github.com/bbobcik/math/releases/download/interchange-v1.0.0/interchange-synopsis-v1.0.0.pdf) | [Source](collatz/interchange/synopsis/synopsis.tex) |
| The last time below | [Research story · 3 pages](https://github.com/bbobcik/math/releases/download/interchange-v1.0.0/interchange-origins-v1.0.0.pdf) | [Source](collatz/interchange/origins/origins.tex) |

Two parity records can agree for arbitrarily many steps and differ
only by `001` versus `010`. In the first case a path from a smaller
start first reaches the original path at a specified step. In the
second case there is no such meeting through that step. We allow
any incoming duration but count only meetings at which the incoming
path has used no more odd steps than the original path.

[Proof overview](collatz/interchange/) · [Lean statements](collatz/interchange/verification/Interchange/Statements.lean) · [Verification guide](collatz/interchange/verification/) · [Review guide](collatz/interchange/REVIEW.md)

## Verify a release

Download the source archive and all eight assets from the same signed GitHub
release. Extract the archive and place the three PDFs, their three detached
signatures, `SHA256SUMS` and `SHA256SUMS.asc` beside `bbobcik.asc` in the
extracted directory.

From that directory, display the [public key](bbobcik.asc) fingerprint and
compare it with an independently trusted copy before importing the key.

```sh
gpg --show-keys --fingerprint bbobcik.asc
# D474 A836 70D9 09FD 9221  C014 20FF F260 D3D8 F6EC
```

If the fingerprint matches, verify the signed manifest, the three PDF
signatures and the checksums of the PDFs and source files.

```sh
(
  set -e
  gpg --import bbobcik.asc
  gpg --verify SHA256SUMS.asc SHA256SUMS
  for pdf in ./*.pdf; do
    gpg --verify "$pdf.asc" "$pdf"
  done
  sha256sum -c SHA256SUMS
)
```
