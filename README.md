# Mathematics

Mathematical preprints and Lean sources.

Boleslav Bobčík · <bolek@bobcik.com> · [Public repository](https://github.com/bbobcik/math)

[Changelog](CHANGELOG.md) · [Licensing](LICENSE.md) · [CC BY 4.0 for documents and illustrations](LICENSES/CC-BY-4.0.txt) · [MIT for code and Lean proofs](LICENSES/MIT.txt)

## Collatz

### Uniform growth of pruned 3x+1 trees

| Document | PDF | TeX |
|---|---|---|
| Uniform growth of pruned 3x+1 trees | [Preprint · 33 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-v1.1.1.pdf) | [Source](collatz/conjecture-c/paper/) |
| Counting backwards in Collatz trees | [Illustrated proof sketch · 7 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-synopsis-v1.1.1.pdf) | [Source](collatz/conjecture-c/synopsis/) |
| From binary digits to Conjecture C | [Research story · 5 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-origins-v1.1.1.pdf) | [Source](collatz/conjecture-c/origins/) |

[Zenodo DOI 10.5281/zenodo.25610570](https://doi.org/10.5281/zenodo.25610570) · [Signed release v1.1.1](https://github.com/bbobcik/math/releases/tag/conjecture-c-v1.1.1) · [Lean proof](collatz/formal/)

The preprint proves Applegate–Lagarias Conjecture C. The smallest and largest
pruned inverse trees have the same exponential growth rate, $4/3$, even when
the root varies with depth. The question of whether every positive orbit
reaches 1 remains open.

[Read the statement](collatz/) or [reproduce the proof checks](collatz/conjecture-c/verification/).

### Verify the Conjecture C release

Extract the source archive for the same tag. Put all three PDFs, their signatures,
`SHA256SUMS` and `SHA256SUMS.asc` in the extracted repository root.
Check the [public key](bbobcik.asc) fingerprint against an independently
trusted copy before relying on the signatures.

```sh
gpg --show-keys --fingerprint bbobcik.asc
# D474 A836 70D9 09FD 9221  C014 20FF F260 D3D8 F6EC
gpg --import bbobcik.asc
gpg --verify SHA256SUMS.asc SHA256SUMS
for pdf in conjecture-c*-v1.1.1.pdf; do
  gpg --verify "$pdf.asc" "$pdf" || exit 1
done
sha256sum -c SHA256SUMS
```

### Exact-depth asymptotics and parity statistics in pruned 3x+1 trees

[Preprint · 19 pages](https://github.com/bbobcik/math/releases/download/exact-depth-v1.0.0/exact-depth-v1.0.0.pdf) · [Illustrated synopsis · 6 pages](https://github.com/bbobcik/math/releases/download/exact-depth-v1.0.0/exact-depth-synopsis-v1.0.0.pdf) · [Research story · 5 pages](https://github.com/bbobcik/math/releases/download/exact-depth-v1.0.0/exact-depth-origins-v1.0.0.pdf)

[Zenodo DOI 10.5281/zenodo.25610713](https://doi.org/10.5281/zenodo.25610713) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/exact-depth-v1.0.0) · [Sources and verification](collatz/exact-depth/) · [Lean statements](collatz/formal/Collatz/ExactDepth.lean)

For almost every 3-adic unit root, the leaf count divided by $(4/3)^k$
tends to a positive limit and the leaf weights approach the binomial law
with parameters $k$ and $1/4$ in total variation. A separate theorem on parity patterns holds
for every eligible root, including 1.
